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
# $\frac{1}{2}$-Derivations and Transposed Poisson Structures on $\widetilde{L_{-1,\mu}}^5$

Formalizes the classification of $\frac{1}{2}$-derivations and transposed Poisson algebra
structures on `DeformativeSV5 K (t : K)` ($\widetilde{L_{-1,\mu}}^5$) for $\mu = t \in \mathbb{Z}$
over any field `K` of characteristic zero (`main.tex:834-841, 857, 1152-1163`,
`arXiv:2408.14160v1`), including the Erratum 4 disproof of Theorem `\ref{maini4}` and its
Corollary on `DeformativeSV5`.

## Formalization Notes

* **Erratum 4 (`main.tex:1153-1163`, `arXiv:2408.14160v1`)**: Theorem `\ref{maini4}` and its
  Corollary claim every $\frac{1}{2}$-derivation on $\widetilde{L_{-1,\mu}}^5$ ($\mu \in
  \mathbb{Z}$) is trivial and no nontrivial transposed Poisson structure exists. For all
  $t \in \mathbb{Z}$ ($\mu = t$), `sv5Eta` gives codimension-$1$ derived ideal and 2-parameter
  families `sv5CentralDeriv` and `sv5TPMul` (`sv5_exists_isDeltaDerivation_inv_two_not_smul_id`,
  `sv5_exists_isTransposedPoissonAlgebra`).
-/

public section

namespace Papers.arxiv_2408_14160

open scoped DirectSum

/-! ### 1. Invariant Linear Functional `sv5Eta` and Derived Ideal -/

section SV5Defs
variable (K : Type*) [Field K] [CharZero K] [DecidableEq K] (t : ℤ)

/-- Codimension-`1` invariant functional `x ↦ x.modeM (-2 * t) - 2 * x.central.2` vanishing on
the derived ideal of `DeformativeSV5 K (t : K)`. -/
noncomputable def sv5Eta : DeformativeSV5 K (t : K) →ₗ[K] K where
  toFun x := x.modeM (-2 * t) - 2 * x.central.2
  map_add' _ _ := by simp only [add_modeM, add_central, Finsupp.add_apply, Prod.snd_add]; ring
  map_smul' _ _ := by
    simp only [smul_modeM, smul_central, Finsupp.smul_apply, smul_eq_mul, Prod.smul_snd,
      RingHom.id_apply]; ring

/-- Evaluation formula for `sv5Eta`. -/
@[simp, grind =] theorem sv5Eta_apply (x : DeformativeSV5 K (t : K)) :
    sv5Eta K t x = x.modeM (-2 * t) - 2 * x.central.2 := by rfl

/-- `sv5Eta` vanishes on every Witt mode `dfL _ n`. -/
theorem sv5Eta_dfL (n : ℤ) : sv5Eta K t (dfL (cocycleSV5 K (t : K)) n) = 0 := by simp

/-- Evaluation of `sv5Eta` on tensor-density modes `dfM _ n`. -/
theorem sv5Eta_dfM (n : ℤ) : sv5Eta K t (dfM (cocycleSV5 K (t : K)) n) =
    if n = -2 * t then 1 else 0 := by simp [Finsupp.single_apply]

/-- `sv5Eta` vanishes on every half-integer mode `dfY _ n`. -/
theorem sv5Eta_dfY (n : ℤ) : sv5Eta K t (dfY (cocycleSV5 K (t : K)) n) = 0 := by simp

/-- `sv5Eta` vanishes on the central generator `sv5CL`. -/
theorem sv5Eta_sv5CL : sv5Eta K t (sv5CL K (t : K)) = 0 := by simp [sv5CL_def]

/-- `sv5Eta` evaluates to `-2` on the central generator `sv5CY`. -/
theorem sv5Eta_sv5CY : sv5Eta K t (sv5CY K (t : K)) = -2 := by simp [sv5CY_def]

/-- Two-parameter family of nontrivial `2⁻¹`-derivations on `DeformativeSV5 K (t : K)`,
sending `x ↦ sv5Eta K t x • dfCentral _ (w₁, w₂)`. -/
noncomputable def sv5CentralDeriv (w₁ w₂ : K) :
    DeformativeSV5 K (t : K) →ₗ[K] DeformativeSV5 K (t : K) where
  toFun x := sv5Eta K t x • dfCentral (cocycleSV5 K (t : K)) (w₁, w₂)
  map_add' _ _ := by simp only [map_add, add_smul]
  map_smul' _ _ := by simp only [map_smul, smul_eq_mul, smul_smul, RingHom.id_apply]

/-- Evaluation formula for `sv5CentralDeriv`. -/
@[simp, grind =] theorem sv5CentralDeriv_apply (w₁ w₂ : K) (x : DeformativeSV5 K (t : K)) :
    sv5CentralDeriv K t w₁ w₂ x =
      sv5Eta K t x • dfCentral (cocycleSV5 K (t : K)) (w₁, w₂) := by rfl

/-- Two-parameter family of nontrivial transposed Poisson multiplications on
`DeformativeSV5 K (t : K)`. -/
noncomputable def sv5TPMul (a b : K) :
    DeformativeSV5 K (t : K) →ₗ[K] DeformativeSV5 K (t : K) →ₗ[K] DeformativeSV5 K (t : K) :=
  LinearMap.mk₂ K
    (fun x y ↦ (sv5Eta K t x * sv5Eta K t y) • dfCentral (cocycleSV5 K (t : K)) (a, b))
    (fun _ _ _ ↦ by simp only [map_add, add_mul, add_smul])
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, mul_assoc, smul_smul])
    (fun _ _ _ ↦ by simp only [map_add, mul_add, add_smul])
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, mul_left_comm, smul_smul])

/-- Evaluation formula for `sv5TPMul`. -/
@[simp, grind =] theorem sv5TPMul_apply (a b : K) (x y : DeformativeSV5 K (t : K)) :
    sv5TPMul K t a b x y =
      (sv5Eta K t x * sv5Eta K t y) • dfCentral (cocycleSV5 K (t : K)) (a, b) := by rfl
end SV5Defs

section FieldHelpers
private lemma algebraMap_inv_two {K : Type*} [Field K] [CharZero K] :
    algebraMap ℚ K (2⁻¹) = (2 : K)⁻¹ := by rw [map_inv₀, map_ofNat]

private lemma two_mul_inv_two {K : Type*} [Field K] [CharZero K] :
    (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero

private lemma sv5_intDegOffset {K : Type*} [Field K] [CharZero K] (t : ℤ) :
    intDegOffset (2 * (t : K)) = 2 * t := intDegOffset_eq (by push_cast; ring)

private lemma sv5_int_add_half_ne_zero {K : Type*} [Field K] [CharZero K] (m : ℤ) :
    (m : K) + (2 : K)⁻¹ ≠ 0 := fun h ↦ Int.cast_ne_zero.mpr (by omega)
  (show ((2 * m + 1 : ℤ) : K) = 0 by
    push_cast; linear_combination 2 * h - two_mul_inv_two (K := K))

private lemma sv5_alpha_eq_zero {K : Type*} [Field K] [CharZero K] (s : ℤ) (α : ℤ → K)
    (hLL : ∀ m n : ℤ, 2 * ((n : K) - m) * α (m + n) = ((m : K) + n + s) * (α n - α m)) :
    ∀ n : ℤ, α n = 0 := by
  have h0 (n : ℤ) : ((n : K) - s) * α n = -(((n : K) + s) * α 0) := by
    have h := hLL 0 n; simp only [Int.cast_zero, zero_add, sub_zero] at h; linear_combination h
  have ha0 : α 0 = 0 := by
    let m : ℤ := 10 * max s (-s) + 10; let n : ℤ := m + 1
    have hm0 := h0 m; have hn0 := h0 n; have hmn0 := h0 (m + n)
    have hcomb : (((m : K) + n + s) * (m - s) * (m + n - s) * ((n - s) * α n) -
        ((m : K) + n + s) * (n - s) * (m + n - s) * ((m - s) * α m) -
        2 * (n - m) * (m - s) * (n - s) * ((m + n - s) * α (m + n))) = 0 := by
      linear_combination -(((m : K) - s) * ((n : K) - s) * ((m : K) + n - s)) * hLL m n
    push_cast at hm0 hn0 hmn0; rw [hm0, hn0, hmn0] at hcomb
    exact (mul_eq_zero.mp (show 2 * ((m : K) + n + s) * (n - m) * m * n * α 0 = 0 by
      linear_combination hcomb)).resolve_left (by exact_mod_cast mul_ne_zero (mul_ne_zero
        (mul_ne_zero (mul_ne_zero two_ne_zero (by omega)) (by omega)) (by omega)) (by omega))
  have hne (n : ℤ) (hn : n ≠ s) : α n = 0 := (mul_eq_zero.mp
    (by simpa [ha0] using h0 n)).resolve_left (by exact_mod_cast (by omega : n - s ≠ 0))
  intro n; rcases eq_or_ne n s with rfl | hn
  · let m : ℤ := 10 * max n (-n) + 1; have hE := hLL m n
    rw [hne m (by omega), hne (m + n) (by omega), mul_zero, sub_zero] at hE
    exact (mul_eq_zero.mp hE.symm).resolve_left (by exact_mod_cast (by omega : m + n + n ≠ 0))
  · exact hne n hn
end FieldHelpers

section SV5Derived
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {t : ℤ}
local notation "κ₅" => cocycleSV5 K (t : K)

/-- `sv5Eta K t` vanishes identically on every Lie bracket `⁅x, y⁆` of
`DeformativeSV5 K (t : K)`. -/
theorem sv5Eta_lie (x y : DeformativeSV5 K (t : K)) : sv5Eta K t ⁅x, y⁆ = 0 := by
  let f := LinearMap.mk₂ K (fun u v : DeformativeSV5 K (t : K) ↦ sv5Eta K t ⁅u, v⁆)
    (fun _ _ _ ↦ by simp [add_lie]; ring) (fun _ _ _ ↦ by simp [smul_lie])
    (fun _ _ _ ↦ by simp [lie_add]; ring) (fun _ _ _ ↦ by simp [lie_smul])
  have hf0 : f = 0 := by
    refine linearMap_ext ?_ ?_ ?_ ?_ <;> refine fun _ ↦ linearMap_ext ?_ ?_ ?_ ?_
    all_goals intro _; simp only [f, LinearMap.mk₂_apply, LinearMap.zero_apply, sv5Eta_apply,
      df_lie_L_L, df_lie_L_M, df_lie_L_Y, df_lie_M_L, df_lie_M_M, df_lie_M_Y, df_lie_Y_L,
      df_lie_Y_M, df_lie_Y_Y, df_lie_central_left, df_lie_central_right, cocycleSV5_LL,
      cocycleSV5_LM, cocycleSV5_LY, cocycleSV5_MY, cocycleSV5_YY, algebraMap_inv_two, add_modeM,
      smul_modeM, neg_modeM, zero_modeM, add_central, smul_central, neg_central, zero_central,
      dfL_modeM, dfM_modeM, dfY_modeM, dfCentral_modeM, dfL_central, dfM_central, dfY_central,
      dfCentral_central, Finsupp.zero_apply, Finsupp.neg_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_zero, add_zero, neg_zero, mul_zero, sub_zero, smul_eq_mul,
      Prod.snd_add, Prod.snd_zero, mul_ite, mul_one]
    · rename_i m n; split_ifs
      · linear_combination (by exact_mod_cast (by omega : m + n + 2 * t = 0) :
          (m : K) + n + 2 * t = 0)
      · rfl
    · rename_i m n; split_ifs
      · linear_combination -(by exact_mod_cast (by omega : m + n + 2 * t = 0) :
          (m : K) + n + 2 * t = 0)
      · simp
    · rename_i m n; by_cases hm : m + n + 1 = -2 * t
      · have hK : (m : K) + n + 2 * (t : K) + 1 = 0 := by
          exact_mod_cast (by omega : m + n + 2 * t + 1 = 0)
        simp [hm, hK]
        linear_combination (by exact_mod_cast (by omega : m + n + 2 * t + 1 = 0) :
          (m : K) + n + 2 * t + 1 = 0)
      · have hne : m + n + 1 ≠ -(2 * t) := by omega
        have hK : (m : K) + n + 2 * (t : K) + 1 ≠ 0 := by
          exact_mod_cast (by omega : m + n + 2 * t + 1 ≠ 0)
        simp [hne, hK]
  exact LinearMap.congr_fun (LinearMap.congr_fun hf0 x) y

/-- Characterization of the derived ideal of `DeformativeSV5 K (t : K)` as `ker (sv5Eta K t)`. -/
theorem sv5_mem_derivedSeries_one_iff (x : DeformativeSV5 K (t : K)) :
    x ∈ LieAlgebra.derivedSeries K (DeformativeSV5 K (t : K)) 1 ↔ sv5Eta K t x = 0 := by
  let D := LieAlgebra.derivedSeries K (DeformativeSV5 K (t : K)) 1
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hle : Submodule.span K {z : DeformativeSV5 K (t : K) |
        ∃ a b : DeformativeSV5 K (t : K), ⁅a, b⁆ = z} ≤ LinearMap.ker (sv5Eta K t) :=
      Submodule.span_le.mpr (by rintro _ ⟨a, b, rfl⟩; exact sv5Eta_lie a b)
    exact hle (by rwa [← LieAlgebra.coe_derivedSeries_one_eq, LieIdeal.toLieSubalgebra_toSubmodule])
  · have hmem (a b : DeformativeSV5 K (t : K)) : ⁅a, b⁆ ∈ D := by
      change ⁅a, b⁆ ∈ D.toSubmodule; rw [← LieIdeal.toLieSubalgebra_toSubmodule,
        LieAlgebra.coe_derivedSeries_one_eq]; exact Submodule.subset_span ⟨a, b, rfl⟩
    have hinv {r : K} {u : DeformativeSV5 K (t : K)} (a b : DeformativeSV5 K (t : K))
        (hr : r ≠ 0) (hbr : ⁅a, b⁆ = r • u) : u ∈ D :=
      (show u = r⁻¹ • ⁅a, b⁆ by rw [hbr, smul_smul, inv_mul_cancel₀ hr, one_smul]) ▸
        D.smul_mem _ (hmem a b)
    have hL (n : ℤ) : dfL κ₅ n ∈ D := if hn : n = 0 then hn ▸ hinv (dfL κ₅ (-1)) (dfL κ₅ 1)
      two_ne_zero (by simp [cocycleSV5_LL, Prod.mk_zero_zero, dfCentral_zero]) else
      hinv (dfL κ₅ 0) (dfL κ₅ n) (Int.cast_ne_zero.mpr hn)
        (by simp [cocycleSV5_LL, Prod.mk_zero_zero, dfCentral_zero])
    have hY (n : ℤ) : dfY κ₅ n ∈ D := hinv (dfL κ₅ 1) (dfY κ₅ (n - 1))
      (sv5_int_add_half_ne_zero (n + t - 1)) (by rw [df_lie_L_Y, cocycleSV5_LY, dfCentral_zero,
        add_zero, show (1 : ℤ) + (n - 1) = n by omega]; congr 1; push_cast; ring)
    have hM_ne (n : ℤ) (hn : n ≠ -2 * t) : dfM κ₅ n ∈ D := hinv (dfL κ₅ 0) (dfM κ₅ n)
      (Int.cast_ne_zero.mpr (by omega : n + 2 * t ≠ 0)) (by
        rw [df_lie_L_M, cocycleSV5_LM, dfCentral_zero, add_zero, zero_add]
        congr 1; push_cast; ring)
    have hCL : sv5CL K (t : K) ∈ D := by
      have hbr : ⁅dfL κ₅ 2, dfL κ₅ (-2)⁆ + (4 : K) • dfL κ₅ 0 = (2 : K)⁻¹ • sv5CL K (t : K) := by
        rw [df_lie_L_L, cocycleSV5_LL, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
          LieAlgebra.Virasoro.centralCoeff_two, show (algebraMap ℚ K (1 / 2), (0 : K)) =
            (2 : K)⁻¹ • (1, 0) from Prod.ext (by simp) (by simp), dfCentral_smul, sv5CL_def]
        push_cast; module
      have hcl : (2 : K)⁻¹ • sv5CL K (t : K) ∈ D :=
        hbr ▸ D.add_mem (hmem _ _) (D.smul_mem _ (hL 0))
      simpa [smul_smul, two_mul_inv_two] using D.smul_mem (2 : K) hcl
    have hMY : dfM κ₅ (-2 * t) + (2 : K)⁻¹ • sv5CY K (t : K) ∈ D :=
      (show dfM κ₅ (-2 * t) + (2 : K)⁻¹ • sv5CY K (t : K) = ⁅dfY κ₅ (-t - 1), dfY κ₅ (-t)⁆ by
        rw [df_lie_Y_Y, show (-t - 1 : ℤ) + (-t) + 1 = -2 * t by omega,
          show ((-t - (-t - 1) : ℤ) : K) = 1 by push_cast; ring, one_smul, cocycleSV5_YY,
          ite_eq_left_iff.mpr fun h ↦ absurd (by push_cast; ring :
            ((-t - 1 : ℤ) : K) + ((-t : ℤ) : K) + 2 * (t : K) + 1 = 0) h,
          algebraMap_inv_two, show (0, -(((-t - 1 : ℤ) : K) + t + (2 : K)⁻¹)) =
            ((2 : K)⁻¹ • (0, 1) : K × K) from Prod.ext (by simp) (by
            simp only [Prod.smul_snd, smul_eq_mul, mul_one]; push_cast
            linear_combination -two_mul_inv_two (K := K)), dfCentral_smul, sv5CY_def]).symm ▸
        hmem _ _
    have hsum : x.modeM.sum (fun n r ↦ r • dfM κ₅ n) -
        x.modeM (-2 * t) • dfM κ₅ (-2 * t) ∈ D := by
      rw [Finsupp.sum]; by_cases hm : -2 * t ∈ x.modeM.support
      · rw [← Finset.add_sum_erase _ _ hm, add_sub_cancel_left]
        exact D.sum_mem fun n hn ↦ D.smul_mem _ (hM_ne n (Finset.ne_of_mem_erase hn))
      · rw [Finsupp.notMem_support_iff.mp hm, zero_smul, sub_zero]
        exact D.sum_mem fun n hn ↦ D.smul_mem _ (hM_ne n fun h ↦ hm (h ▸ hn))
    have hcz : dfCentral κ₅ x.central =
        x.central.1 • sv5CL K (t : K) + x.central.2 • sv5CY K (t : K) := by
      rw [sv5CL_def, sv5CY_def, ← dfCentral_smul, ← dfCentral_smul, ← dfCentral_add]
      exact congrArg (dfCentral κ₅) (by ext <;> simp)
    rw [sv5Eta_apply, sub_eq_zero] at hx
    have hcomb : x.modeM (-2 * t) • dfM κ₅ (-2 * t) + dfCentral κ₅ x.central =
        x.central.1 • sv5CL K (t : K) + (2 * x.central.2) •
          (dfM κ₅ (-2 * t) + (2 : K)⁻¹ • sv5CY K (t : K)) := by
      rw [hx, hcz, smul_add, smul_smul, mul_right_comm, two_mul_inv_two, one_mul]; abel
    rw [show x = (x.modeL.sum (fun n r ↦ r • dfL κ₅ n) + x.modeY.sum (fun n r ↦ r • dfY κ₅ n)) +
      ((x.modeM.sum (fun n r ↦ r • dfM κ₅ n) - x.modeM (-2 * t) • dfM κ₅ (-2 * t)) +
      (x.modeM (-2 * t) • dfM κ₅ (-2 * t) + dfCentral κ₅ x.central)) by
        nth_rw 1 [eq_sum_generators x]; abel, hcomb, Finsupp.sum, Finsupp.sum]
    exact D.add_mem (D.add_mem (D.sum_mem fun n _ ↦ D.smul_mem _ (hL n))
      (D.sum_mem fun n _ ↦ D.smul_mem _ (hY n)))
      (D.add_mem hsum (D.add_mem (D.smul_mem _ hCL) (D.smul_mem _ hMY)))
end SV5Derived

/-! ### 2. `2⁻¹`-Derivations and Full Classification on `DeformativeSV5` -/

section SV5Helpers
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {t : ℤ}
local notation "κ₅" => cocycleSV5 K (t : K)

private lemma two_smul_half {φ : DeformativeSV5 K (t : K) →ₗ[K] DeformativeSV5 K (t : K)}
    (hφ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ) (x y : DeformativeSV5 K (t : K)) :
    (2 : K) • φ ⁅x, y⁆ = ⁅φ x, y⁆ + ⁅x, φ y⁆ :=
  (isDeltaDerivation_inv_two_iff two_ne_zero).mp hφ x y

private lemma exists_mem_ne_four {a b c d : ℤ} : ∃ n : ℤ, n ≠ a ∧ n ≠ b ∧ n ≠ c ∧ n ≠ d :=
  ⟨1 + max a (-a) + max b (-b) + max c (-c) + max d (-d), by omega, by omega, by omega, by omega⟩

private lemma exists_pair_add_succ_eq (k : ℤ) : ∃ m n : ℤ, m + n + 1 = k ∧ m ≠ n :=
  if hk : k = 1 then ⟨1, -1, by omega, by omega⟩ else ⟨0, k - 1, by omega, by omega⟩

private lemma sv5_modeShape_even {k : ℤ} {x : DeformativeSV5 K (t : K)}
    (hx : x ∈ sv5Grading K (t : K) (2 * k)) :
    x = x.modeL k • dfL κ₅ k + x.modeM k • dfM κ₅ k + dfCentral κ₅ x.central := by
  obtain ⟨hLMg, hYg, _⟩ := (mem_extGrading_iff _ _ _ (sv5CentralGrading K (t : K))).mp hx
  refine DeformativeExt.ext ?_ ?_ (by ext m; simp [hYg m (by omega)]) (by simp) <;>
    · ext m; by_cases hm : m = k <;> simp [hm, Finsupp.single_eq_of_ne, fun h ↦ hLMg m (by omega)]

private lemma sv5_modeShape_odd_Y {k : ℤ} {x : DeformativeSV5 K (t : K)}
    (hx : x ∈ sv5Grading K (t : K) (2 * k + 1)) :
    x = x.modeY k • dfY κ₅ k + dfCentral κ₅ (0, x.central.2) := by
  obtain ⟨hLMg, hYg, hZg⟩ := (mem_extGrading_iff _ _ _ (sv5CentralGrading K (t : K))).mp hx
  rw [sv5CentralGrading_def, mem_prodGrading_iff, scalarGrading_of_ne K (by omega),
    Submodule.mem_bot] at hZg
  refine DeformativeExt.ext (by ext m; simp [(hLMg m (by omega)).1]) (by ext m; simp
    [(hLMg m (by omega)).2]) (by ext m; by_cases hm : m = k <;> simp [hm,
      Finsupp.single_eq_of_ne, fun h ↦ hYg m (by omega)]) (Prod.ext (by simp [hZg.1]) (by simp))

private lemma sv5_central_mem {d g : ℤ}
    {ψ : DeformativeSV5 K (t : K) →ₗ[K] DeformativeSV5 K (t : K)}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (sv5Grading K (t : K)) ((2 : K)⁻¹) d ψ)
    {x : DeformativeSV5 K (t : K)} (hx : x ∈ sv5Grading K (t : K) g) :
    (d + g ≠ 0 → (ψ x).central.1 = 0) ∧ (d + g ≠ -4 * t → (ψ x).central.2 = 0) := by
  have hm := ((mem_extGrading_iff _ _ _ (sv5CentralGrading K (t : K))).mp (hψ.map_mem hx)).2.2
  rw [sv5CentralGrading_def, sv5_intDegOffset (K := K) t, mem_prodGrading_iff] at hm
  exact ⟨fun h0 ↦ (Submodule.mem_bot K).mp ((scalarGrading_of_ne K h0) ▸ hm.1), fun _ ↦
    (Submodule.mem_bot K).mp ((scalarGrading_of_ne K (by omega : d + g ≠ -2 * (2 * t))) ▸ hm.2)⟩

private lemma sv5_psi_central_modes {ψ : DeformativeSV5 K (t : K) →ₗ[K] DeformativeSV5 K (t : K)}
    (hψ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) ψ) (z : K × K) :
    (ψ (dfCentral κ₅ z)).modeL = 0 ∧ (ψ (dfCentral κ₅ z)).modeM = 0 ∧
      (ψ (dfCentral κ₅ z)).modeY = 0 :=
  (mem_center_iff_of_lam_ne_zero (by norm_num : (-1 : K) ≠ 0)).mp
    (mem_center_of_mem_inv_two two_ne_zero hψ (dfCentral_mem_center z))

private lemma sv5_vir_proj {ψ : DeformativeSV5 K (t : K) →ₗ[K] DeformativeSV5 K (t : K)}
    (hψ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) ψ) :
    ∃ c : K, ∀ n : ℤ, (ψ (dfL κ₅ n)).modeL = c • Finsupp.single n 1 ∧
      (ψ (dfL κ₅ n)).central.1 = 0 := by
  let projL : DeformativeSV5 K (t : K) →ₗ[K] LieAlgebra.Virasoro K :=
    { toFun := fun x ↦ ⟨x.modeL, x.central.1⟩
      map_add' := fun _ _ ↦ LieAlgebra.Virasoro.ext rfl rfl
      map_smul' := fun _ _ ↦ LieAlgebra.Virasoro.ext rfl rfl }
  have hpL (m : ℤ) : projL (dfL κ₅ m) = LieAlgebra.Virasoro.d K m :=
    LieAlgebra.Virasoro.ext (by simp [projL]) (by simp [projL])
  have hpC (z : K × K) : projL (dfCentral κ₅ z) = z.1 • LieAlgebra.Virasoro.c K :=
    LieAlgebra.Virasoro.ext (by simp [projL]) (by simp [projL])
  have hpM (m : ℤ) : projL (dfM κ₅ m) = 0 :=
    LieAlgebra.Virasoro.ext (by simp [projL]) (by simp [projL])
  have hpY (m : ℤ) : projL (dfY κ₅ m) = 0 :=
    LieAlgebra.Virasoro.ext (by simp [projL]) (by simp [projL])
  have hproj (x y : DeformativeSV5 K (t : K)) : projL ⁅x, y⁆ = ⁅projL x, projL y⁆ := by
    let B := LinearMap.mk₂ K (fun u v ↦ projL ⁅u, v⁆ - ⁅projL u, projL v⁆)
      (fun _ _ _ ↦ by simp [add_lie]; abel) (fun _ _ _ ↦ by simp [smul_lie, smul_sub])
      (fun _ _ _ ↦ by simp [lie_add]; abel) (fun _ _ _ ↦ by simp [lie_smul, smul_sub])
    have hB : B = 0 := by
      refine linearMap_ext ?_ ?_ ?_ ?_ <;> refine fun _ ↦ linearMap_ext ?_ ?_ ?_ ?_
      all_goals intro _; simp only [B, LinearMap.mk₂_apply, LinearMap.zero_apply, sub_eq_zero,
        df_lie_L_L, df_lie_L_M, df_lie_L_Y, df_lie_M_L, df_lie_M_M, df_lie_M_Y, df_lie_Y_L,
        df_lie_Y_M, df_lie_Y_Y, df_lie_central_left, df_lie_central_right, map_neg, map_add,
        map_smul, map_zero, hpL, hpC, hpM, hpY, LieAlgebra.Virasoro.lie_d,
        LieAlgebra.Virasoro.lie_c_left, LieAlgebra.Virasoro.lie_c_right, smul_lie, lie_smul,
        zero_lie, lie_zero, zero_smul, smul_zero, add_zero, neg_zero, cocycleSV5_LL, cocycleSV5_LM,
        cocycleSV5_LY, cocycleSV5_MY, cocycleSV5_YY, Prod.fst_zero]
      split_ifs <;> simp only [zero_smul, add_zero, Int.cast_smul_eq_zsmul K]
    exact sub_eq_zero.mp (LinearMap.congr_fun (LinearMap.congr_fun hB x) y)
  let liftL : LieAlgebra.Virasoro K →ₗ⁅K⁆ DeformativeSV5 K (t : K) :=
    (sv5VirSubalgebra K (t : K)).incl.comp (sv5VirSubalgebraEquiv K (t : K)).symm.toLieHom
  have hd (n : ℤ) : liftL (LieAlgebra.Virasoro.d K n) = dfL κ₅ n :=
    sv5VirSubalgebraEquiv_symm_d K _ n
  have hc : liftL (LieAlgebra.Virasoro.c K) = sv5CL K (t : K) := sv5VirSubalgebraEquiv_symm_c K _
  have hpl : projL ∘ₗ liftL.toLinearMap = LinearMap.id := LieAlgebra.Virasoro.linearMap_ext_d_c
    (fun n ↦ by simp [LieHom.coe_toLinearMap, hd, hpL])
    (by simp [LieHom.coe_toLinearMap, hc, sv5CL_def, hpC])
  have hpl_apply (w : LieAlgebra.Virasoro K) : projL (liftL w) = w := LinearMap.congr_fun hpl w
  let Φ : LieAlgebra.Virasoro K →ₗ[K] LieAlgebra.Virasoro K := projL ∘ₗ ψ ∘ₗ liftL.toLinearMap
  obtain ⟨c, hΦc⟩ := LieAlgebra.Virasoro.exists_eq_smul_id_of_isDeltaDerivation_inv_two (φ := Φ)
    fun u v ↦ by simp only [Φ, LinearMap.comp_apply, LieHom.coe_toLinearMap, LieHom.map_lie,
      hψ (liftL u) (liftL v), map_smul, map_add, hproj, hpl_apply]
  refine ⟨c, fun n ↦ ?_⟩
  have hn : projL (ψ (dfL κ₅ n)) = c • LieAlgebra.Virasoro.d K n := by
    simpa [Φ, LieHom.coe_toLinearMap, hd n] using
      LinearMap.congr_fun hΦc (LieAlgebra.Virasoro.d K n)
  exact ⟨by simpa [projL] using congrArg LieAlgebra.Virasoro.mode hn,
    by simpa [projL] using congrArg LieAlgebra.Virasoro.central hn⟩

private lemma sv5_sub_smul_mem_center
    {ψ : DeformativeSV5 K (t : K) →ₗ[K] DeformativeSV5 K (t : K)}
    (hψ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) ψ) (c : K)
    (hL : ∀ n, ψ (dfL κ₅ n) - c • dfL κ₅ n ∈ LieAlgebra.center K (DeformativeSV5 K (t : K)))
    (hM : ∀ n, ψ (dfM κ₅ n) - c • dfM κ₅ n ∈ LieAlgebra.center K (DeformativeSV5 K (t : K)))
    (hY : ∀ n, ψ (dfY κ₅ n) - c • dfY κ₅ n ∈ LieAlgebra.center K (DeformativeSV5 K (t : K)))
    (z : DeformativeSV5 K (t : K)) :
    ψ z - c • z ∈ LieAlgebra.center K (DeformativeSV5 K (t : K)) := by
  let Φ : DeformativeSV5 K (t : K) →ₗ[K] DeformativeSV5 K (t : K) := ψ - c • LinearMap.id
  let C := LieAlgebra.center K (DeformativeSV5 K (t : K))
  have hs (f : ℤ →₀ K) (g : ℤ → DeformativeSV5 K (t : K)) (hg : ∀ n, Φ (g n) ∈ C) :
      Φ (f.sum fun n r ↦ r • g n) ∈ C := by
    rw [Finsupp.sum, map_sum]
    exact C.sum_mem fun n _ ↦ (map_smul Φ _ _).symm ▸ C.smul_mem _ (hg n)
  change Φ z ∈ C; rw [eq_sum_generators z, map_add, map_add, map_add]
  exact C.add_mem (C.add_mem (C.add_mem (hs _ _ hL) (hs _ _ hM)) (hs _ _ hY))
    (C.sub_mem (mem_center_of_mem_inv_two two_ne_zero hψ (dfCentral_mem_center _))
      (C.smul_mem _ (dfCentral_mem_center _)))

private lemma sv5_eq_smul_add_eta {ψ : DeformativeSV5 K (t : K) →ₗ[K] DeformativeSV5 K (t : K)}
    (hψ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) ψ) (c : K) (z₀ : K × K)
    (hcent : ∀ z, ψ z - c • z ∈ LieAlgebra.center K (DeformativeSV5 K (t : K)))
    (hMt : ψ (dfM κ₅ (-2 * t)) = c • dfM κ₅ (-2 * t) + dfCentral κ₅ z₀)
    (x : DeformativeSV5 K (t : K)) : ψ x = c • x + sv5Eta K t x • dfCentral κ₅ z₀ := by
  have hu : x - sv5Eta K t x • dfM κ₅ (-2 * t) ∈
      LieAlgebra.derivedSeries K (DeformativeSV5 K (t : K)) 1 := by
    rw [sv5_mem_derivedSeries_one_iff, map_sub, map_smul, sv5Eta_dfM,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, smul_eq_mul, mul_one, sub_self]
  have hψu := eq_smul_of_mem_derivedSeries_one_of_sub_mem_center two_ne_zero hψ hcent hu
  rw [map_sub, map_smul, hMt] at hψu
  rw [show ψ x = (ψ x - sv5Eta K t x • (c • dfM κ₅ (-2 * t) + dfCentral κ₅ z₀)) +
    sv5Eta K t x • (c • dfM κ₅ (-2 * t) + dfCentral κ₅ z₀) by abel, hψu]; module
end SV5Helpers

section SV5Derivations
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {t : ℤ}
local notation "κ₅" => cocycleSV5 K (t : K)

/-- Every `sv5CentralDeriv K t w₁ w₂` is a `(2 : K)⁻¹`-derivation of
`DeformativeSV5 K (t : K)`. -/
theorem isDeltaDerivation_sv5CentralDeriv (w₁ w₂ : K) :
    LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) (sv5CentralDeriv K t w₁ w₂) := fun _ _ ↦ by
  simp only [sv5CentralDeriv_apply, sv5Eta_lie, zero_smul, smul_lie, lie_smul,
    df_lie_central_left, df_lie_central_right, smul_zero, add_zero]

/-- `sv5CentralDeriv K t w₁ w₂` is scalar if and only if `(w₁, w₂) = (0, 0)`. -/
theorem sv5CentralDeriv_not_eq_smul_id {w₁ w₂ : K} (hw : w₁ ≠ 0 ∨ w₂ ≠ 0) :
    ¬ ∃ c : K, sv5CentralDeriv K t w₁ w₂ = c • LinearMap.id := by
  rintro ⟨c, hc⟩
  have hL := congrArg (·.modeL 0) (LinearMap.congr_fun hc (dfL κ₅ 0))
  simp only [sv5CentralDeriv_apply, sv5Eta_dfL, zero_smul, zero_modeL, Finsupp.zero_apply,
    LinearMap.smul_apply, LinearMap.id_apply, smul_modeL, dfL_modeL, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at hL
  have hc0 : c = 0 := hL.symm; subst hc0
  have hM := congrArg (·.central) (LinearMap.congr_fun hc (dfM κ₅ (-2 * t)))
  simp only [sv5CentralDeriv_apply, sv5Eta_dfM, ↓reduceIte, one_smul, dfCentral_central,
    zero_smul, LinearMap.zero_apply, zero_central, Prod.ext_iff] at hM
  exact absurd hM (not_and_or.mpr hw)

private lemma sv5_homog_even_shapes {j : ℤ}
    {ψ : DeformativeSV5 K (t : K) →ₗ[K] DeformativeSV5 K (t : K)}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (sv5Grading K (t : K)) ((2 : K)⁻¹) (2 * j) ψ) :
    ∃ c₀ : K, (j ≠ 0 → c₀ = 0) ∧
      (∀ n : ℤ, ψ (dfL κ₅ n) = c₀ • dfL κ₅ n + dfCentral κ₅ (0, (ψ (dfL κ₅ n)).central.2)) ∧
      (∀ n : ℤ, ψ (dfM κ₅ n) = (ψ (dfM κ₅ n)).modeM (n + j) • dfM κ₅ (n + j) +
        dfCentral κ₅ (ψ (dfM κ₅ n)).central) ∧
      (∀ n : ℤ, ψ (dfY κ₅ n) = (ψ (dfY κ₅ n)).modeY (n + j) • dfY κ₅ (n + j) +
        dfCentral κ₅ (0, (ψ (dfY κ₅ n)).central.2)) := by
  let CG := sv5CentralGrading K (t : K); have h2ψ := two_smul_half hψ.1
  have hL_mem (n : ℤ) := (show 2 * (n + j) = 2 * j + 2 * n by omega) ▸
    hψ.map_mem (dfL_mem_extGrading κ₅ _ _ CG n)
  have hY_eq (n : ℤ) := sv5_modeShape_odd_Y <| (show 2 * (n + j) + 1 = 2 * j + (2 * n + 1) by
    omega) ▸ hψ.map_mem (dfY_mem_extGrading κ₅ _ _ CG n)
  obtain ⟨c₀, hcL⟩ := sv5_vir_proj hψ.1
  have hc₀_ne : j ≠ 0 → c₀ = 0 := fun _ ↦ by
    have h0 := ((mem_extGrading_iff _ _ _ CG).mp (hL_mem 0)).1 0 (by omega)
    simpa [h0.1] using (congrArg (fun f : ℤ →₀ K ↦ f 0) (hcL 0).1).symm
  have hM_modeL (k : ℤ) : (ψ (dfM κ₅ k)).modeL (k + j) = 0 := by
    obtain ⟨m, n, hmn, _⟩ := exists_pair_add_succ_eq k; have hbr := h2ψ (dfY κ₅ m) (dfY κ₅ n)
    rw [df_lie_Y_Y, hmn, map_add, map_smul, hY_eq m, hY_eq n] at hbr
    have hL := congrArg (·.modeL (k + j)) hbr
    simp only [add_lie, smul_lie, lie_add, lie_smul, df_lie_central_left, df_lie_central_right,
      df_lie_Y_Y, add_modeL, smul_modeL, dfM_modeL, dfCentral_modeL, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul, (sv5_psi_central_modes hψ.1 _).1, Finsupp.zero_apply,
      mul_zero, add_zero] at hL
    push_cast at hL; rw [← mul_assoc, mul_eq_zero] at hL
    exact hL.resolve_left (by exact_mod_cast (by omega : 2 * (n - m) ≠ 0))
  have hM_eq (n : ℤ) : ψ (dfM κ₅ n) = (ψ (dfM κ₅ n)).modeM (n + j) • dfM κ₅ (n + j) +
      dfCentral κ₅ (ψ (dfM κ₅ n)).central := by
    have hs := sv5_modeShape_even ((show 2 * (n + j) = 2 * j + 2 * n by omega) ▸
      hψ.map_mem (dfM_mem_extGrading κ₅ _ _ CG n))
    rwa [hM_modeL n, zero_smul, zero_add] at hs
  let α : ℤ → K := fun n ↦ (ψ (dfL κ₅ n)).modeM (n + j)
  have hL_tmp (n : ℤ) : ψ (dfL κ₅ n) = c₀ • dfL κ₅ n + α n • dfM κ₅ (n + j) +
      dfCentral κ₅ (0, (ψ (dfL κ₅ n)).central.2) := by
    have hs := sv5_modeShape_even (hL_mem n)
    have h1 : (ψ (dfL κ₅ n)).modeL (n + j) • dfL κ₅ (n + j) = c₀ • dfL κ₅ n := by
      by_cases hj : j = 0
      · subst hj; simp [congrArg (fun f : ℤ →₀ K ↦ f n) (hcL n).1]
      · simp [congrArg (fun f : ℤ →₀ K ↦ f (n + j)) (hcL n).1, hc₀_ne hj]
    conv_lhs => rw [hs, h1, show (ψ (dfL κ₅ n)).central =
      (0, (ψ (dfL κ₅ n)).central.2) from Prod.ext (hcL n).2 rfl]
  have hα : ∀ n : ℤ, α n = 0 := sv5_alpha_eq_zero (j + 2 * t) α fun m n ↦ by
    have hbr := h2ψ (dfL κ₅ m) (dfL κ₅ n)
    rw [df_lie_L_L, map_add, map_smul, hL_tmp (m + n)] at hbr
    conv_rhs at hbr => rw [hL_tmp m, hL_tmp n]
    have hm := congrArg (·.modeM (m + n + j)) hbr
    simp only [add_lie, smul_lie, lie_add, lie_smul, df_lie_central_left, df_lie_central_right,
      df_lie_L_L, df_lie_M_L, df_lie_L_M, cocycleSV5_LM, dfCentral_zero, add_modeM, smul_modeM,
      neg_modeM, dfL_modeM, dfM_modeM, dfCentral_modeM, add_zero, smul_zero, zero_add,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, show n + (m + j) = m + n + j by
      omega, show m + (n + j) = m + n + j by omega, Finsupp.single_eq_same, smul_eq_mul,
      mul_one, (sv5_psi_central_modes hψ.1 _).2.1] at hm
    push_cast at hm ⊢; linear_combination hm
  exact ⟨c₀, hc₀_ne, fun n ↦ by have h := hL_tmp n; rwa [hα n, zero_smul, add_zero] at h,
    hM_eq, hY_eq⟩

private lemma sv5_homog_even_coeffs {j : ℤ} {c₀ : K}
    {ψ : DeformativeSV5 K (t : K) →ₗ[K] DeformativeSV5 K (t : K)}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (sv5Grading K (t : K)) ((2 : K)⁻¹) (2 * j) ψ)
    (hc₀_ne : j ≠ 0 → c₀ = 0)
    (hL_eq : ∀ n : ℤ, ψ (dfL κ₅ n) = c₀ • dfL κ₅ n + dfCentral κ₅ (0, (ψ (dfL κ₅ n)).central.2))
    (hM_eq : ∀ n : ℤ, ψ (dfM κ₅ n) = (ψ (dfM κ₅ n)).modeM (n + j) • dfM κ₅ (n + j) +
      dfCentral κ₅ (ψ (dfM κ₅ n)).central)
    (hY_eq : ∀ n : ℤ, ψ (dfY κ₅ n) = (ψ (dfY κ₅ n)).modeY (n + j) • dfY κ₅ (n + j) +
      dfCentral κ₅ (0, (ψ (dfY κ₅ n)).central.2)) :
    (∀ n : ℤ, (ψ (dfM κ₅ n)).modeM (n + j) = if j = 0 then c₀ else 0) ∧
    (∀ n : ℤ, (ψ (dfY κ₅ n)).modeY (n + j) = if j = 0 then c₀ else 0) := by
  have h2ψ := two_smul_half hψ.1
  let δ : ℤ → K := fun n ↦ (ψ (dfM κ₅ n)).modeM (n + j)
  let σ : ℤ → K := fun n ↦ (ψ (dfY κ₅ n)).modeY (n + j)
  have hLM_eq (m n : ℤ) : 2 * ((m : K) + n + 2 * t) * δ (m + n) =
      c₀ * ((m : K) + n + 2 * t) + ((m : K) + n + j + 2 * t) * δ n := by
    have hbr := h2ψ (dfL κ₅ m) (dfM κ₅ n)
    rw [df_lie_L_M, cocycleSV5_LM, dfCentral_zero, add_zero, map_smul, hM_eq (m + n)] at hbr
    conv_rhs at hbr => rw [hL_eq m, hM_eq n]
    have hm := congrArg (·.modeM (m + n + j)) hbr
    simp only [add_lie, smul_lie, lie_add, lie_smul, df_lie_central_left, df_lie_central_right,
      df_lie_L_M, cocycleSV5_LM, dfCentral_zero, add_modeM, smul_modeM, dfM_modeM,
      dfCentral_modeM, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, show m + (n +
      j) = m + n + j by omega, show (m + n = m + n + j ↔ j = 0) by omega, ↓reduceIte,
      smul_eq_mul, mul_ite, mul_one, mul_zero, add_zero] at hm
    rw [show (if j = 0 then c₀ * ((n : K) - -1 * m + 2 * t) else 0) =
      c₀ * ((n : K) - -1 * m + 2 * t) by by_cases hj : j = 0 <;> simp [hj, hc₀_ne]] at hm
    dsimp only [δ]; push_cast at hm ⊢; linear_combination hm
  have hYY_eq (m n : ℤ) : 2 * ((n : K) - m) * δ (m + n + 1) =
      ((n : K) - m - j) * σ m + ((n : K) - m + j) * σ n := by
    have hbr := h2ψ (dfY κ₅ m) (dfY κ₅ n)
    rw [df_lie_Y_Y, map_add, map_smul, hM_eq (m + n + 1)] at hbr
    conv_rhs at hbr => rw [hY_eq m, hY_eq n]
    have hm := congrArg (·.modeM (m + n + 1 + j)) hbr
    simp only [add_lie, smul_lie, lie_add, lie_smul, df_lie_central_left, df_lie_central_right,
      df_lie_Y_Y, add_modeM, smul_modeM, dfM_modeM, dfCentral_modeM, add_zero, Finsupp.smul_apply,
      Finsupp.add_apply, show m + j + n + 1 = m + n + 1 + j by omega, show m + (n + j) + 1 =
      m + n + 1 + j by omega, Finsupp.single_eq_same, smul_eq_mul, mul_one,
      (sv5_psi_central_modes hψ.1 _).2.1] at hm
    dsimp only [δ, σ] at hm ⊢; push_cast at hm ⊢; linear_combination hm
  by_cases hj : j = 0
  · subst hj; simp only [↓reduceIte]
    have hδ_ne (n : ℤ) (hn : n ≠ -2 * t) : δ n = c₀ := by
      have h := hLM_eq 0 n; simp only [Int.cast_zero, zero_add] at h
      have h_eq : ((n : K) + 2 * t) * (δ n - c₀) = 0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h_eq).resolve_left
        (by exact_mod_cast (by omega : n + 2 * t ≠ 0)))
    have hσ (m : ℤ) : σ m = c₀ := by
      have hsum (p q : ℤ) (hpq : p ≠ q) (hpqt : p + q + 1 ≠ -2 * t) : σ p + σ q = 2 * c₀ := by
        have h := hYY_eq p q; rw [hδ_ne _ hpqt] at h
        have h_eq : ((q : K) - p) * (σ p + σ q - 2 * c₀) = 0 := by
          push_cast at h ⊢; linear_combination -h
        exact sub_eq_zero.mp ((mul_eq_zero.mp h_eq).resolve_left
          (by exact_mod_cast (by omega : q - p ≠ 0)))
      let M : ℤ := 1 + max m (-m) + max (-2 * t) (2 * t)
      have h1 := hsum m (2 * M + 10) (by omega) (by omega)
      have h2 := hsum (2 * M + 10) (2 * M + 11) (by omega) (by omega)
      have h3 := hsum m (2 * M + 11) (by omega) (by omega)
      exact mul_left_cancel₀ two_ne_zero (by linear_combination h1 - h2 + h3)
    refine ⟨fun n ↦ ?_, hσ⟩
    by_cases hn : n = -2 * t
    · subst hn; have h := hYY_eq (-t - 1) (-t); rw [hσ (-t - 1), hσ (-t)] at h
      simp only [show (-t - 1 : ℤ) + (-t) + 1 = -2 * t by omega] at h
      exact mul_left_cancel₀ two_ne_zero (by push_cast at h ⊢; linear_combination h)
    · exact hδ_ne n hn
  · simp only [hj, ↓reduceIte]; have hc₀ := hc₀_ne hj
    have hδ_not (k : ℤ) (hk : k ≠ j - 2 * t) : δ k = 0 := by
      have h := hLM_eq 0 k; simp only [Int.cast_zero, zero_add, hc₀, zero_mul] at h
      have h_eq : ((k : K) - j + 2 * t) * δ k = 0 := by linear_combination h
      exact (mul_eq_zero.mp h_eq).resolve_left (by exact_mod_cast (by omega : k - j + 2 * t ≠ 0))
    have hδ (n : ℤ) : δ n = 0 := by
      by_cases hnj : n = j - 2 * t
      · subst hnj; have h1 := hLM_eq 1 (j - 2 * t)
        rw [hδ_not _ (by omega), hc₀, zero_mul, mul_zero, zero_add] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left
          (by exact_mod_cast (by omega : 1 + (j - 2 * t) + j + 2 * t ≠ 0))
      · exact hδ_not n hnj
    refine ⟨hδ, fun m ↦ ?_⟩
    have h := hYY_eq m (m - j); rw [hδ] at h
    have h_eq : (-2 * (j : K)) * σ m = 0 := by push_cast at h ⊢; linear_combination -h
    exact (mul_eq_zero.mp h_eq).resolve_left (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hj))

private lemma sv5_homog_even {j : ℤ}
    {ψ : DeformativeSV5 K (t : K) →ₗ[K] DeformativeSV5 K (t : K)}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (sv5Grading K (t : K)) ((2 : K)⁻¹) (2 * j) ψ) :
    (j ≠ 0 → j ≠ 2 * t → ψ = 0) ∧
      (j = 2 * t → j ≠ 0 → ∃ w₁ w₂ : K, ψ = sv5CentralDeriv K t w₁ w₂) ∧
      (j = 0 → ∃ c w₁ w₂ : K, ψ = c • LinearMap.id + sv5CentralDeriv K t w₁ w₂) := by
  obtain ⟨c₀, hc₀_ne, hL_eq, hM_eq, hY_eq⟩ := sv5_homog_even_shapes hψ
  obtain ⟨hδ, hσ⟩ := sv5_homog_even_coeffs hψ hc₀_ne hL_eq hM_eq hY_eq
  have hsub_cent := sv5_sub_smul_mem_center hψ.1 c₀
    (fun n ↦ by rw [hL_eq n, add_sub_cancel_left]; exact dfCentral_mem_center _)
    (fun n ↦ by rw [hM_eq n, hδ n]; by_cases hj : j = 0 <;> simp [hj, hc₀_ne])
    (fun n ↦ by rw [hY_eq n, hσ n]; by_cases hj : j = 0 <;> simp [hj, hc₀_ne])
  let z₀ := (ψ (dfM κ₅ (-2 * t))).central
  have hf := sv5_eq_smul_add_eta hψ.1 c₀ z₀ hsub_cent (by
    rw [hM_eq (-2 * t), hδ (-2 * t)]; by_cases hj : j = 0 <;> simp [hj, hc₀_ne, z₀])
  refine ⟨fun hj _ ↦ LinearMap.ext fun x ↦ ?_, fun _ hj0 ↦ ⟨z₀.1, z₀.2, LinearMap.ext fun x ↦ by
    rw [hf x, hc₀_ne hj0, zero_smul, zero_add]; rfl⟩,
    fun hj ↦ by subst hj; exact ⟨c₀, z₀.1, z₀.2, LinearMap.ext fun x ↦ by rw [hf x]; rfl⟩⟩
  have hc := sv5_central_mem hψ (dfM_mem_extGrading κ₅ _ _ (sv5CentralGrading K (t : K)) (-2 * t))
  rw [hf x, hc₀_ne hj, zero_smul, zero_add, show z₀ = (0, 0) from Prod.ext (hc.1 (by omega))
    (hc.2 (by omega)), Prod.mk_zero_zero, dfCentral_zero, smul_zero]; rfl

private lemma sv5_homog_odd {j : ℤ}
    {ψ : DeformativeSV5 K (t : K) →ₗ[K] DeformativeSV5 K (t : K)}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (sv5Grading K (t : K)) ((2 : K)⁻¹)
      (2 * j + 1) ψ) : ψ = 0 := by
  classical
  have h2ψ := two_smul_half hψ.1; let CG := sv5CentralGrading K (t : K)
  let α : ℤ → K := fun n ↦ (ψ (dfL κ₅ n)).modeY (n + j)
  let β : ℤ → K := fun n ↦ (ψ (dfM κ₅ n)).modeY (n + j)
  let γ : ℤ → K := fun n ↦ (ψ (dfY κ₅ n)).modeL (n + j + 1)
  let δ : ℤ → K := fun n ↦ (ψ (dfY κ₅ n)).modeM (n + j + 1)
  have hL_shape (n : ℤ) : ψ (dfL κ₅ n) =
      α n • dfY κ₅ (n + j) + dfCentral κ₅ (0, (ψ (dfL κ₅ n)).central.2) :=
    sv5_modeShape_odd_Y <| (show 2 * (n + j) + 1 = (2 * j + 1) + 2 * n by omega) ▸
      hψ.map_mem (dfL_mem_extGrading κ₅ _ _ CG n)
  have hM_shape (n : ℤ) : ψ (dfM κ₅ n) =
      β n • dfY κ₅ (n + j) + dfCentral κ₅ (0, (ψ (dfM κ₅ n)).central.2) :=
    sv5_modeShape_odd_Y <| (show 2 * (n + j) + 1 = (2 * j + 1) + 2 * n by omega) ▸
      hψ.map_mem (dfM_mem_extGrading κ₅ _ _ CG n)
  have hY_shape (n : ℤ) : ψ (dfY κ₅ n) = γ n • dfL κ₅ (n + j + 1) +
      δ n • dfM κ₅ (n + j + 1) + dfCentral κ₅ (ψ (dfY κ₅ n)).central :=
    sv5_modeShape_even <| (show 2 * (n + j + 1) = (2 * j + 1) + (2 * n + 1) by omega) ▸
      hψ.map_mem (dfY_mem_extGrading κ₅ _ _ CG n)
  have hcomm_ne (n : ℤ) (hn1 : n ≠ -j - 1) (hn2 : n ≠ 2 * t - j - 1) (x) :
      ψ ⁅x, dfY κ₅ n⁆ = ⁅ψ x, dfY κ₅ n⁆ ∧ ψ ⁅x, dfY κ₅ n⁆ = ⁅x, ψ (dfY κ₅ n)⁆ := by
    have hΘ := isHomogeneousDeltaDerivation_commutator_ad (sv5Grading K (t : K))
      (dfY_mem_extGrading κ₅ _ _ CG n) hψ
    rw [show (2 * j + 1) + (2 * n + 1) = 2 * (j + n + 1) by omega] at hΘ
    have hqx := LinearMap.congr_fun ((sv5_homog_even hΘ).1 (by omega) (by omega)) x
    rw [commutator_ad_apply, LinearMap.zero_apply, sub_eq_zero] at hqx
    have h2 := h2ψ x (dfY κ₅ n); rw [← hqx, two_smul] at h2; exact ⟨hqx, add_left_cancel h2⟩
  have hex (c : ℤ) := exists_mem_ne_four (a := -j - 1) (b := 2 * t - j - 1) (c := c) (d := 0)
  have hβ (m : ℤ) : β m = 0 := by
    obtain ⟨n, hn1, hn2, _, _⟩ := hex (m + j); have h1 := (hcomm_ne n hn1 hn2 (dfM κ₅ m)).1
    rw [df_lie_M_Y, cocycleSV5_MY, dfCentral_zero, map_zero, hM_shape m] at h1
    have hm := congrArg (·.modeM (m + j + n + 1)) h1
    simp only [add_lie, smul_lie, df_lie_central_left, df_lie_Y_Y, zero_modeM, Finsupp.zero_apply,
      add_modeM, smul_modeM, dfM_modeM, dfCentral_modeM, add_zero, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] at hm
    push_cast at hm; exact (mul_eq_zero.mp hm.symm).resolve_right (by exact_mod_cast (by omega :
      n - (m + j) ≠ 0))
  have hγ (m : ℤ) : γ m = 0 := by
    obtain ⟨n, hn1, hn2, _, _⟩ := hex 0; have h1 := (hcomm_ne n hn1 hn2 (dfY κ₅ m)).1
    rw [df_lie_Y_Y, map_add, map_smul, hM_shape (m + n + 1), hβ, zero_smul, zero_add,
      hY_shape m] at h1
    have hy := congrArg (·.modeY (m + j + 1 + n)) h1
    simp only [add_lie, smul_lie, df_lie_L_Y, df_lie_M_Y, cocycleSV5_MY, dfCentral_zero,
      df_lie_central_left, add_modeY, smul_modeY, dfCentral_modeY, dfY_modeY, Finsupp.smul_apply,
      smul_zero, add_zero, Finsupp.single_eq_same, smul_eq_mul, mul_one, neg_add_cancel, zero_mul,
      sub_zero, (sv5_psi_central_modes hψ.1 _).2.2, Finsupp.zero_apply] at hy
    exact (mul_eq_zero.mp hy.symm).resolve_right fun heq ↦
      sv5_int_add_half_ne_zero (K := K) (n + t) (by push_cast; linear_combination heq)
  have hLY_eq {m n : ℤ} (hn1 : n ≠ -j - 1) (hn2 : n ≠ 2 * t - j - 1) :
      ((n : K) + (2 : K)⁻¹ + t) * δ (m + n) = ((m : K) + n + j + 1 + 2 * t) * δ n ∧
      ((n : K) + (2 : K)⁻¹ + t) * δ (m + n) = α m * ((n : K) - m - j) := by
    obtain ⟨h1, h2⟩ := hcomm_ne n hn1 hn2 (dfL κ₅ m)
    have hLHS : (ψ ⁅dfL κ₅ m, dfY κ₅ n⁆).modeM (m + n + j + 1) =
        ((n : K) + (2 : K)⁻¹ + t) * δ (m + n) := by
      rw [df_lie_L_Y, cocycleSV5_LY, dfCentral_zero, add_zero, map_smul, hY_shape (m + n), hγ,
        zero_smul, zero_add]
      simp only [smul_modeM, add_modeM, dfM_modeM, dfCentral_modeM, add_zero, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]; ring
    have hm1 := congrArg (·.modeM (m + n + j + 1)) h1
    have hm2 := congrArg (·.modeM (m + n + j + 1)) h2
    rw [hLHS, hL_shape m] at hm1; rw [hLHS, hY_shape n, hγ n, zero_smul, zero_add] at hm2
    simp only [add_lie, smul_lie, lie_add, lie_smul, df_lie_central_left, df_lie_central_right,
      add_zero, df_lie_Y_Y, df_lie_L_M, cocycleSV5_LM, dfCentral_zero, add_modeM, smul_modeM,
      dfM_modeM, dfCentral_modeM, Finsupp.smul_apply, show m + j + n + 1 = m + n + j + 1 by
      omega, show m + (n + j + 1) = m + n + j + 1 by omega, Finsupp.single_eq_same, smul_eq_mul,
      mul_one] at hm1 hm2
    push_cast at hm1 hm2 ⊢; exact ⟨by linear_combination hm2, by linear_combination hm1⟩
  have hδ (k : ℤ) : δ k = 0 := by
    have hδ_ne (n : ℤ) (hn1 : n ≠ -j - 1) (hn2 : n ≠ 2 * t - j - 1) : δ n = 0 := by
      have h := (hLY_eq (m := 0) hn1 hn2).1; rw [zero_add, Int.cast_zero, zero_add] at h
      have h2 := two_mul_inv_two (K := K)
      have h_eq : ((2 * (j + t) + 1 : ℤ) : K) * δ n = 0 := by
        push_cast; linear_combination -2 * h + δ n * h2
      exact (mul_eq_zero.mp h_eq).resolve_left (Int.cast_ne_zero.mpr (by omega))
    obtain ⟨n₀, hn1, hn2, _, _⟩ := hex 0; have h := (hLY_eq (m := k - n₀) hn1 hn2).1
    rw [hδ_ne n₀ hn1 hn2, mul_zero, show k - n₀ + n₀ = k by omega] at h
    exact (mul_eq_zero.mp h).resolve_left fun heq ↦
      sv5_int_add_half_ne_zero (K := K) (n₀ + t) (by push_cast; linear_combination heq)
  have hα (m : ℤ) : α m = 0 := by
    obtain ⟨n, hn1, hn2, _, _⟩ := hex (m + j)
    have h := (hLY_eq (m := m) hn1 hn2).2; rw [hδ (m + n), mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (by exact_mod_cast (by omega : n - m - j ≠ 0))
  have hcent := sv5_sub_smul_mem_center hψ.1 (0 : K)
    (fun n ↦ by rw [hL_shape n, hα n]; simp) (fun n ↦ by rw [hM_shape n, hβ n]; simp)
    (fun n ↦ by rw [hY_shape n, hγ n, hδ n]; simp)
  exact LinearMap.ext fun x ↦ by
    rw [sv5_eq_smul_add_eta hψ.1 0 (0, 0) hcent (by
      have h2 := (sv5_central_mem hψ (dfM_mem_extGrading κ₅ _ _ CG (-2 * t))).2 (by omega)
      rw [hM_shape (-2 * t), hβ (-2 * t), zero_smul, zero_add, h2, zero_smul, zero_add]) x,
      zero_smul, zero_add, Prod.mk_zero_zero, dfCentral_zero, smul_zero]; rfl

/-- **Full classification of `2⁻¹`-derivations on `DeformativeSV5 K (t : K)`**: every
`(2 : K)⁻¹`-derivation has the form `c • LinearMap.id + sv5CentralDeriv K t w₁ w₂`. -/
theorem sv5_isDeltaDerivation_inv_two_iff
    {φ : DeformativeSV5 K (t : K) →ₗ[K] DeformativeSV5 K (t : K)} :
    LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ ↔
      ∃ c w₁ w₂ : K, φ = c • LinearMap.id + sv5CentralDeriv K t w₁ w₂ := by
  classical
  refine ⟨fun hφ ↦ ?_, fun ⟨c, w₁, w₂, h⟩ ↦ h ▸
    (LieAlgebra.IsDeltaDerivation.smul_id_of_two_mul_eq_one
      two_mul_inv_two c).add (isDeltaDerivation_sv5CentralDeriv w₁ w₂)⟩
  let ℒ := sv5Grading K (t : K)
  obtain ⟨S, hS⟩ := exists_finset_lieSpan_eq_top_SV5 K (t : K)
  obtain ⟨T, -, hT0, hT⟩ := exists_finset_sum_gradeProj_minimal ℒ hS hφ
  let f := LieAlgebra.gradeProj ℒ φ
  have hzero (g : ℤ) (hg0 : g ≠ 0) (hg1 : g ≠ 4 * t) : f g = 0 := by
    have hhom := hφ.isHomogeneousDeltaDerivation_gradeProj ℒ g
    rcases Int.even_or_odd g with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · dsimp only [f]; rw [show j + j = 2 * j by omega] at hhom ⊢
      exact (sv5_homog_even hhom).1 (by omega) (by omega)
    · exact sv5_homog_odd hhom
  obtain ⟨c, w₁₀, w₂₀, hc⟩ :=
    (sv5_homog_even (hφ.isHomogeneousDeltaDerivation_gradeProj ℒ 0)).2.2 rfl
  by_cases ht : t = 0
  · subst ht
    have hsum : φ = f 0 := by
      rw [hT, Finset.sum_subset Finset.subset_union_left (s₂ := T ∪ {0}) fun g _ hg ↦ hT0 g hg,
        ← Finset.sum_subset Finset.subset_union_right (s₁ := {0}) (s₂ := T ∪ {0})
          fun g _ hg ↦ hzero g (by simpa using hg) (by simpa using hg),
        Finset.sum_singleton]
    exact ⟨c, w₁₀, w₂₀, by dsimp only [f] at hsum; rw [hsum, hc]⟩
  · have hsum : φ = f 0 + f (4 * t) := by
      have hsub := Finset.sum_subset Finset.subset_union_left (s₂ := T ∪ {0, 4 * t})
        (f := f) fun g _ hg ↦ hT0 g hg
      rw [hT, hsub, ← Finset.sum_subset Finset.subset_union_right (s₁ := {0, 4 * t})
        (s₂ := T ∪ {0, 4 * t}) fun g _ hg ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
          exact hzero g hg.1 hg.2,
        Finset.sum_pair (by omega : (0 : ℤ) ≠ 4 * t)]
    have h4 := hφ.isHomogeneousDeltaDerivation_gradeProj ℒ (4 * t)
    rw [show (4 * t : ℤ) = 2 * (2 * t) by omega] at h4
    obtain ⟨w₁₁, w₂₁, hw⟩ := (sv5_homog_even h4).2.1 rfl (by omega)
    refine ⟨c, w₁₀ + w₁₁, w₂₀ + w₂₁, LinearMap.ext fun x ↦ ?_⟩
    dsimp only [f] at hsum; rw [show (2 * (2 * t) : ℤ) = 4 * t by omega] at hw
    rw [hsum, LinearMap.add_apply, hc, hw]
    simp [← Prod.mk_add_mk, dfCentral_add, smul_add, add_assoc]

/-- **Erratum 4 (`main.tex:1153-1155`, Theorem `\ref{maini4}` on `SV5`)**: for every `t : ℤ`,
`DeformativeSV5 K (t : K)` admits a non-scalar `(2 : K)⁻¹`-derivation, namely
`sv5CentralDeriv K t 1 0`. -/
theorem sv5_exists_isDeltaDerivation_inv_two_not_smul_id (t : ℤ) :
    ∃ φ : DeformativeSV5 K (t : K) →ₗ[K] DeformativeSV5 K (t : K),
      LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ ∧ ¬ ∃ c : K, φ = c • LinearMap.id :=
  ⟨sv5CentralDeriv K t 1 0, isDeltaDerivation_sv5CentralDeriv 1 0,
    sv5CentralDeriv_not_eq_smul_id (Or.inl one_ne_zero)⟩
end SV5Derivations

/-! ### 3. Transposed Poisson Structures and Classification on `DeformativeSV5` -/

section SV5TransposedPoisson
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {t : ℤ}
local notation "κ₅" => cocycleSV5 K (t : K)

/-- Every `sv5TPMul K t a b` is a transposed Poisson multiplication on
`DeformativeSV5 K (t : K)`. -/
theorem isTransposedPoissonMul_sv5TPMul (a b : K) :
    LieAlgebra.IsTransposedPoissonMul (sv5TPMul K t a b) := by
  rw [isTransposedPoissonMul_iff_two_smul]
  refine ⟨fun _ _ ↦ by simp [mul_comm], fun _ _ _ ↦ ?_, fun _ _ _ ↦ by
    simp only [sv5TPMul_apply, sv5Eta_lie, mul_zero, zero_smul, smul_zero, smul_lie, lie_smul,
      df_lie_central_left, df_lie_central_right, add_zero]⟩
  have hC : sv5Eta K t (dfCentral κ₅ (a, b)) = -2 * b := by simp
  simp only [sv5TPMul_apply, LinearMap.smul_apply, map_smul, hC, smul_smul]; congr 1; ring

/-- `sv5TPMul K t a b` defines a nontrivial transposed Poisson algebra structure on
`DeformativeSV5 K (t : K)` if and only if `a ≠ 0 ∨ b ≠ 0`. -/
theorem isTransposedPoissonAlgebra_sv5TPMul_iff (a b : K) :
    LieAlgebra.IsTransposedPoissonAlgebra (sv5TPMul K t a b) ↔ a ≠ 0 ∨ b ≠ 0 := by
  rw [LieAlgebra.isTransposedPoissonAlgebra_iff]
  refine ⟨fun ⟨hne, _, _⟩ ↦ ?_, fun hab ↦ ⟨fun h0 ↦ ?_,
    deformativeSV5_nonabelian K _, isTransposedPoissonMul_sv5TPMul a b⟩⟩
  · by_contra h; push Not at h
    exact hne (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [h.1, h.2, Prod.mk_zero_zero])
  · have hm := congrArg (·.central) <|
      LinearMap.congr_fun (LinearMap.congr_fun h0 (dfM κ₅ (-2 * t))) (dfM κ₅ (-2 * t))
    simp only [sv5TPMul_apply, sv5Eta_dfM, ↓reduceIte, mul_one, one_smul, LinearMap.zero_apply,
      dfCentral_central, zero_central, Prod.ext_iff] at hm
    exact absurd hm (not_and_or.mpr hab)

/-- **Full classification of transposed Poisson structures on `DeformativeSV5 K (t : K)`**: every
transposed Poisson multiplication has the form `sv5TPMul K t a b`. -/
theorem sv5_isTransposedPoissonMul_iff
    {mul : DeformativeSV5 K (t : K) →ₗ[K] DeformativeSV5 K (t : K) →ₗ[K]
      DeformativeSV5 K (t : K)} :
    LieAlgebra.IsTransposedPoissonMul mul ↔ ∃ a b : K, mul = sv5TPMul K t a b := by
  refine ⟨fun hmul ↦ ?_, fun ⟨a, b, h⟩ ↦ h ▸ isTransposedPoissonMul_sv5TPMul a b⟩
  have hderiv (z) := sv5_isDeltaDerivation_inv_two_iff.mp
    (isDeltaDerivation_inv_two_mulLeft two_ne_zero hmul z)
  have hc_zero (z : DeformativeSV5 K (t : K)) :
      ∃ w₁ w₂ : K, mul z = sv5CentralDeriv K t w₁ w₂ := by
    obtain ⟨c, w₁, w₂, hz⟩ := hderiv z; obtain ⟨c₀, _, _, hL0⟩ := hderiv (dfL κ₅ 0)
    obtain ⟨_, _, _, hL1⟩ := hderiv (dfL κ₅ 1)
    have h01 := hmul.mul_comm (dfL κ₅ 0) (dfL κ₅ 1); rw [hL0, hL1] at h01
    have hc0 : c₀ = 0 := by simpa using congrArg (·.modeL 1) h01
    have hcomm0 := hmul.mul_comm z (dfL κ₅ 0); rw [hz, hL0, hc0, zero_smul, zero_add] at hcomm0
    have hc_z : c = 0 := by simpa using congrArg (·.modeL 0) hcomm0
    rw [hc_z, zero_smul, zero_add] at hz; exact ⟨w₁, w₂, hz⟩
  obtain ⟨a, b, hMt⟩ := hc_zero (dfM κ₅ (-2 * t))
  refine ⟨a, b, LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
  obtain ⟨w₁, w₂, hx⟩ := hc_zero x
  have hcomm := hmul.mul_comm x (dfM κ₅ (-2 * t)); rw [hx, hMt] at hcomm
  simp only [sv5CentralDeriv_apply, sv5Eta_dfM, ↓reduceIte, one_smul] at hcomm
  rw [hx, sv5CentralDeriv_apply, hcomm, smul_smul, mul_comm (sv5Eta K t y), sv5TPMul_apply]

/-- `sv5TPMul K t 1 0` is a nontrivial transposed Poisson algebra structure on
`DeformativeSV5 K (t : K)`. -/
theorem isTransposedPoissonAlgebra_sv5TPMul_one_zero (t : ℤ) :
    LieAlgebra.IsTransposedPoissonAlgebra (sv5TPMul K t 1 0) :=
  (isTransposedPoissonAlgebra_sv5TPMul_iff 1 0).mpr (Or.inl one_ne_zero)

/-- **Erratum 4 (`main.tex:1161-1163`, Corollary on `SV5`)**: for every `t : ℤ`,
`DeformativeSV5 K (t : K)` admits a nontrivial transposed Poisson algebra structure. -/
theorem sv5_exists_isTransposedPoissonAlgebra (t : ℤ) :
    ∃ mul : DeformativeSV5 K (t : K) →ₗ[K] DeformativeSV5 K (t : K) →ₗ[K]
        DeformativeSV5 K (t : K), LieAlgebra.IsTransposedPoissonAlgebra mul :=
  ⟨sv5TPMul K t 1 0, isTransposedPoissonAlgebra_sv5TPMul_one_zero (K := K) t⟩

/-- Negated-universal form of the **Erratum 4** refutation of the Corollary (`main.tex:1161-1163`)
on `DeformativeSV5 K (t : K)`. -/
theorem sv5_not_forall_not_isTransposedPoissonAlgebra (t : ℤ) :
    ¬ ∀ mul : DeformativeSV5 K (t : K) →ₗ[K] DeformativeSV5 K (t : K) →ₗ[K]
        DeformativeSV5 K (t : K), ¬ LieAlgebra.IsTransposedPoissonAlgebra mul := fun h ↦
  let ⟨mul, hm⟩ := sv5_exists_isTransposedPoissonAlgebra (K := K) t
  h mul hm
end SV5TransposedPoisson

/-- Non-vacuity of the standing hypotheses for `DeformativeSV5 K (t : K)`: over `ℚ` with
`t = 0`, the Lie algebra is inhabited and non-abelian. -/
theorem sv5_standing_nonvacuous :
    Nonempty (DeformativeSV5 ℚ (0 : ℤ)) ∧ ∃ x y : DeformativeSV5 ℚ (0 : ℤ), ⁅x, y⁆ ≠ 0 :=
  ⟨⟨0⟩, deformativeSV5_nonabelian ℚ _⟩

end Papers.arxiv_2408_14160
