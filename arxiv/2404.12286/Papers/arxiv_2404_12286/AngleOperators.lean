module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fumio Hiroshima, Noriaki Teranishi,
   "Conjugate Operators of 1D-harmonic Oscillator", arXiv:2404.12286 (v1),
   https://arxiv.org/abs/2404.12286. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12286.GaussianHermite

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Angle Operators `S_0, S_1`, Shift Extensions `L_{A0}, L_{A1}`, and Lemmas 4.2–4.3

Formalization of the operators `(a*)⁻¹ a`, `a (a*)⁻¹`, `S_0 = (i/2) log((a*)⁻¹ a)`,
`S_1 = (i/2) log(a (a*)⁻¹)`, their bounded-shift counterparts `L_{A0}, L_{A1}`,
**Lemma 4.2 (`\label{super}`)**, **Lemma 4.3** (unboundedness), and the domain disjointness
`D(S_0) ⊂ ℓ²_e`, `D(S_1) ⊂ ℓ²_o`, `D(S_0) ∩ D(S_1) = {0}` from Sections 4.1–4.2 of
Fumio Hiroshima and Noriaki Teranishi, *Conjugate Operators of 1D-harmonic Oscillator*
(`arXiv:2404.12286v1`).

## Main declarations

- `opB0`, `opB1`, `opS0`, `opS1`: `(a*)⁻¹ a`, `a (a*)⁻¹`, `S_0`, and `S_1`.
- `shiftB0CLM`, `shiftB1CLM`, `opLA0`, `opLA1`: the bounded shift operators
  `√((N + 2)/(N + 1)) L²`, `√((N + 1)/(N + 2)) L²` and `L_{A0}, L_{A1}`.
- `opLog_opB0_superCoherentVec`, `subspaceS0_le_opLog_opB0_domain`,
  `opLog_opB1_creatOp_superCoherentVec`, `subspaceS1_le_opLog_opB1_domain`:
  **Lemma 4.2 (`\label{super}`)**.
- `not_isBoundedOp_opLog_opB0`, `not_isBoundedOp_opLog_opB1`: **Lemma 4.3**.
- `opS0_domain_le_ell2Even`, `opS1_domain_le_ell2Odd`, `opS0_domain_inf_opS1_domain_eq_bot`:
  parity inclusions and `D(S_0) ∩ D(S_1) = {0}`.

## Source correspondence

Corresponds to `CAOT2.tex` (`arXiv:2404.12286v1`):
Section 4.1 (lines 684–735, 864–872) and Section 4.2 definitions (lines 966–974).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2404_12286

/-- `B_0 = (a*)⁻¹ a` on `ℓ²(ℕ)`. -/
@[expose]
def opB0 : ell2 →ₗ.[ℂ] ell2 :=
  opComp creatInvOp annihOp

/-- `B_1 = a (a*)⁻¹` on `ℓ²(ℕ)`. -/
@[expose]
def opB1 : ell2 →ₗ.[ℂ] ell2 :=
  opComp annihOp creatInvOp

/-- `S_0 = (i / 2) log((a*)⁻¹ a)` on `ℓ²(ℕ)` (Section 4.1). -/
@[expose]
def opS0 : ell2 →ₗ.[ℂ] ell2 :=
  (Complex.I / 2) • opLog opB0

/-- `S_1 = (i / 2) log(a (a*)⁻¹)` on `ℓ²(ℕ)` (Section 4.1). -/
@[expose]
def opS1 : ell2 →ₗ.[ℂ] ell2 :=
  (Complex.I / 2) • opLog opB1

private lemma sqrt_ratio_b0_sq_le (n : ℕ) :
    Real.sqrt (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ 2 ≤ 2 := by
  have hnn : (0 : ℝ) ≤ ((n : ℝ) + 2) / ((n : ℝ) + 1) := by positivity
  rw [Real.sq_sqrt hnn]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma sqrt_ratio_b1_sq_le (n : ℕ) :
    Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ 2 ≤ 1 := by
  have hnn : (0 : ℝ) ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2) := by positivity
  rw [Real.sq_sqrt hnn]
  exact (div_le_one (by positivity)).mpr (by linarith)

/-- Bounded shift operator `√((N + 2) / (N + 1)) L²` on `ℓ²(ℕ)` (Section 4.2). -/
@[expose]
def shiftB0CLM : ell2 →L[ℂ] ell2 :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        mkEll2 (fun n ↦ (Real.sqrt (((n : ℝ) + 2) / ((n : ℝ) + 1)) : ℂ) * φ (n + 2))
          (((summable_nat_add_iff 2).mpr (ell2_summable_norm_sq φ)).mul_left 2 |>.of_nonneg_of_le
            (fun _ ↦ sq_nonneg _) fun n ↦ by
              simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
                mul_pow]
              exact mul_le_mul_of_nonneg_right (sqrt_ratio_b0_sq_le n) (sq_nonneg _))
      map_add' := fun φ ψ ↦ by ext n; simp [mul_add]
      map_smul' := fun c φ ↦ by ext n; simp [lp.coeFn_smul]; ring }
    (Real.sqrt 2)
    (fun φ ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt zero_le_two,
        ell2_norm_sq_eq_tsum, ell2_norm_sq_eq_tsum]
      have hφ := ell2_summable_norm_sq φ
      have h2 := ((summable_nat_add_iff 2).mpr hφ).mul_left 2
      have hle_pt : ∀ n : ℕ,
          ‖(Real.sqrt (((n : ℝ) + 2) / ((n : ℝ) + 1)) : ℂ) * φ (n + 2)‖ ^ 2 ≤
            2 * ‖φ (n + 2)‖ ^ 2 := fun n ↦ by
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
        exact mul_le_mul_of_nonneg_right (sqrt_ratio_b0_sq_le n) (sq_nonneg _)
      have hlhs : Summable fun n : ℕ ↦
          ‖(Real.sqrt (((n : ℝ) + 2) / ((n : ℝ) + 1)) : ℂ) * φ (n + 2)‖ ^ 2 :=
        h2.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle_pt
      calc ∑' n : ℕ, ‖(Real.sqrt (((n : ℝ) + 2) / ((n : ℝ) + 1)) : ℂ) * φ (n + 2)‖ ^ 2
          ≤ ∑' n : ℕ, 2 * ‖φ (n + 2)‖ ^ 2 := hlhs.tsum_le_tsum hle_pt h2
        _ = 2 * ∑' n : ℕ, ‖φ (n + 2)‖ ^ 2 := tsum_mul_left
        _ ≤ 2 * ∑' n : ℕ, ‖φ n‖ ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ zero_le_two
            have hsplit := hφ.sum_add_tsum_nat_add 2
            linarith [Finset.sum_nonneg (s := Finset.range 2)
              (f := fun n ↦ ‖φ n‖ ^ 2) (fun _ _ ↦ sq_nonneg _)])

@[simp]
theorem shiftB0CLM_apply (φ : ell2) (n : ℕ) :
    shiftB0CLM φ n = (Real.sqrt (((n : ℝ) + 2) / ((n : ℝ) + 1)) : ℂ) * φ (n + 2) :=
  rfl

/-- Bounded shift operator `√((N + 1) / (N + 2)) L²` on `ℓ²(ℕ)` (Section 4.2). -/
@[expose]
def shiftB1CLM : ell2 →L[ℂ] ell2 :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        mkEll2 (fun n ↦ (Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) : ℂ) * φ (n + 2))
          (((summable_nat_add_iff 2).mpr (ell2_summable_norm_sq φ)).of_nonneg_of_le
            (fun _ ↦ sq_nonneg _) fun n ↦ by
              simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
                mul_pow]
              simpa using mul_le_mul_of_nonneg_right (sqrt_ratio_b1_sq_le n) (sq_nonneg _))
      map_add' := fun φ ψ ↦ by ext n; simp [mul_add]
      map_smul' := fun c φ ↦ by ext n; simp [lp.coeFn_smul]; ring }
    1
    (fun φ ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ell2_norm_sq_eq_tsum, ell2_norm_sq_eq_tsum]
      have hφ := ell2_summable_norm_sq φ
      have h2 := (summable_nat_add_iff 2).mpr hφ
      have hle_pt : ∀ n : ℕ,
          ‖(Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) : ℂ) * φ (n + 2)‖ ^ 2 ≤
            ‖φ (n + 2)‖ ^ 2 := fun n ↦ by
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
        simpa using mul_le_mul_of_nonneg_right (sqrt_ratio_b1_sq_le n) (sq_nonneg _)
      have hlhs : Summable fun n : ℕ ↦
          ‖(Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) : ℂ) * φ (n + 2)‖ ^ 2 :=
        h2.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle_pt
      calc ∑' n : ℕ, ‖(Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) : ℂ) * φ (n + 2)‖ ^ 2
          ≤ ∑' n : ℕ, ‖φ (n + 2)‖ ^ 2 := hlhs.tsum_le_tsum hle_pt h2
        _ ≤ ∑' n : ℕ, ‖φ n‖ ^ 2 := by
            have hsplit := hφ.sum_add_tsum_nat_add 2
            linarith [Finset.sum_nonneg (s := Finset.range 2)
              (f := fun n ↦ ‖φ n‖ ^ 2) (fun _ _ ↦ sq_nonneg _)])

@[simp]
theorem shiftB1CLM_apply (φ : ell2) (n : ℕ) :
    shiftB1CLM φ n = (Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) : ℂ) * φ (n + 2) :=
  rfl

/-- `L_{A0} = (i / 2) log(√((N + 2)/(N + 1)) L²)` (Section 4.2). -/
@[expose]
def opLA0 : ell2 →ₗ.[ℂ] ell2 :=
  (Complex.I / 2) • opLog (shiftB0CLM.toLinearMap.toPMap ⊤)

theorem opLA0_def : opLA0 = (Complex.I / 2) • opLog (shiftB0CLM.toLinearMap.toPMap ⊤) := rfl

/-- `L_{A1} = (i / 2) log(√((N + 1)/(N + 2)) L²)` (Section 4.2). -/
@[expose]
def opLA1 : ell2 →ₗ.[ℂ] ell2 :=
  (Complex.I / 2) • opLog (shiftB1CLM.toLinearMap.toPMap ⊤)

theorem opLA1_def : opLA1 = (Complex.I / 2) • opLog (shiftB1CLM.toLinearMap.toPMap ⊤) := rfl

theorem mem_opB0_domain_iff {φ : ell2} :
    φ ∈ opB0.domain ↔ φ ∈ annihOp.domain ∧ φ 1 = 0 := by
  rw [opB0, opComp_domain, mem_opCompDomain_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [mem_creatInvOp_domain_iff, annihOp_apply] at h2
    simpa using h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [mem_creatInvOp_domain_iff, annihOp_apply, h2, mul_zero]

theorem opB0_apply {φ : ell2} (hφ : φ ∈ opB0.domain) (n : ℕ) :
    opB0 ⟨φ, hφ⟩ n = shiftB0CLM φ n := by
  change creatInvOp ⟨annihOp ⟨φ, (mem_opB0_domain_iff.mp hφ).1⟩, _⟩ n = _
  rw [creatInvOp_apply, annihOp_apply, shiftB0CLM_apply, ← mul_assoc]
  congr 1
  have hcalc : (Real.sqrt ((n : ℝ) + 1))⁻¹ * Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) =
      Real.sqrt (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
    rw [Real.sqrt_div (by positivity), div_eq_inv_mul]
    push_cast; ring_nf
  exact_mod_cast hcalc

theorem mem_opB1_domain_iff {φ : ell2} :
    φ ∈ opB1.domain ↔ φ 0 = 0 := by
  rw [opB1, opComp_domain, mem_opCompDomain_iff]
  constructor
  · rintro ⟨h1, _⟩; exact h1
  · intro h0
    refine ⟨h0, ?_⟩
    rw [mem_annihOp_domain_iff]
    have hsum := (summable_nat_add_iff 1).mpr (ell2_summable_norm_sq φ)
    refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rw [creatInvOp_apply, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity)]
    have hle : (n : ℝ) * ((n : ℝ) + 1)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (by positivity)).mpr (by linarith)
    calc (n : ℝ) * (((n : ℝ) + 1)⁻¹ * ‖φ (n + 1)‖ ^ 2)
        = ((n : ℝ) * ((n : ℝ) + 1)⁻¹) * ‖φ (n + 1)‖ ^ 2 := by ring
      _ ≤ 1 * ‖φ (n + 1)‖ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = ‖φ (n + 1)‖ ^ 2 := one_mul _

theorem opB1_apply {φ : ell2} (hφ : φ ∈ opB1.domain) (n : ℕ) :
    opB1 ⟨φ, hφ⟩ n = shiftB1CLM φ n := by
  change annihOp ⟨creatInvOp ⟨φ, mem_opB1_domain_iff.mp hφ⟩, _⟩ n = _
  rw [annihOp_apply, creatInvOp_apply, shiftB1CLM_apply, ← mul_assoc]
  congr 1
  have hcalc : Real.sqrt ((n : ℝ) + 1) * (Real.sqrt (((n + 1 : ℕ) : ℝ) + 1))⁻¹ =
      Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
    rw [Real.sqrt_div (by positivity), div_eq_mul_inv]
    push_cast; ring_nf
  exact_mod_cast hcalc

theorem shiftB0CLM_superCoherentVec (β : ℂ) (hβ : ‖β‖ < 1) :
    shiftB0CLM (superCoherentVec β hβ) = β • superCoherentVec β hβ := by
  ext n
  rw [shiftB0CLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]
    have h2 : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [h2, superCoherentVec_apply_even, superCoherentVec_apply_even]
    rw [Nat.factorial_succ, pow_succ']
    have hfac : (((2 * (k + 1)).factorial : ℝ)) =
        (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2k, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hsqrt : Real.sqrt (((2 * k : ℕ) : ℝ) + 2) / Real.sqrt (((2 * k : ℕ) : ℝ) + 1) *
        Real.sqrt ((2 * (k + 1)).factorial : ℝ) =
        2 * ((k : ℝ) + 1) * Real.sqrt ((2 * k).factorial : ℝ) := by
      rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      push_cast
      have hpos1 : 0 < Real.sqrt (2 * (k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hsq2 : Real.sqrt (2 * (k : ℝ) + 2) ^ 2 = 2 * (k : ℝ) + 2 :=
        Real.sq_sqrt (by positivity)
      have h2eq : (2 * (k : ℝ) + 2) = 2 * ((k : ℝ) + 1) := by ring
      field_simp [hpos1.ne']
      rw [show 2 * (k : ℝ) + 2 = 2 * ((k : ℝ) + 1) by ring] at hsq2
      have hsq2' : Real.sqrt (2 * ((k : ℝ) + 1)) ^ 2 = 2 * ((k : ℝ) + 1) := hsq2
      linarith [hsq2']
    have hsqrt' : (Real.sqrt ((((2 * k : ℕ) : ℝ) + 2) / (((2 * k : ℕ) : ℝ) + 1)) : ℂ) *
        (Real.sqrt ((2 * (k + 1)).factorial : ℝ) : ℂ) =
        ((2 * ((k : ℝ) + 1) : ℝ) : ℂ) * (Real.sqrt ((2 * k).factorial : ℝ) : ℂ) := by
      rw [Real.sqrt_div (by positivity)]
      exact_mod_cast hsqrt
    have hk1 : (((k + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [show (((k + 1) * k.factorial : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) by
      push_cast; rfl]
    calc (Real.sqrt ((((2 * k : ℕ) : ℝ) + 2) / (((2 * k : ℕ) : ℝ) + 1)) : ℂ) *
            ((β / 2) * (β / 2) ^ k / (((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ)) *
              (Real.sqrt ((2 * (k + 1)).factorial : ℝ) : ℂ))
        = (β / 2) * (β / 2) ^ k / (((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ)) *
            ((Real.sqrt ((((2 * k : ℕ) : ℝ) + 2) / (((2 * k : ℕ) : ℝ) + 1)) : ℂ) *
              (Real.sqrt ((2 * (k + 1)).factorial : ℝ) : ℂ)) := by ring
      _ = (β / 2) * (β / 2) ^ k / (((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ)) *
            (((2 * ((k : ℝ) + 1) : ℝ) : ℂ) * (Real.sqrt ((2 * k).factorial : ℝ) : ℂ)) := by
            rw [hsqrt']
      _ = β * ((β / 2) ^ k / (k.factorial : ℂ) * (Real.sqrt ((2 * k).factorial : ℝ) : ℂ)) := by
            push_cast; field_simp [hk1, hfk]
  · have h2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
    rw [h2, superCoherentVec_apply_odd, superCoherentVec_apply_odd, mul_zero, mul_zero]

theorem shiftB1CLM_creatOp_superCoherentVec (β : ℂ) (hβ : ‖β‖ < 1) :
    shiftB1CLM (creatOp ⟨superCoherentVec β hβ, by
        have hdom := superCoherent_mem_creatOp_pow_domain β hβ 1
        rw [LinearPMap.pow_domain, LinearPMap.domainPow_one] at hdom
        exact hdom⟩) =
      β • creatOp ⟨superCoherentVec β hβ, by
        have hdom := superCoherent_mem_creatOp_pow_domain β hβ 1
        rw [LinearPMap.pow_domain, LinearPMap.domainPow_one] at hdom
        exact hdom⟩ := by
  let v := creatOp ⟨superCoherentVec β hβ, by
    have hdom := superCoherent_mem_creatOp_pow_domain β hβ 1
    rw [LinearPMap.pow_domain, LinearPMap.domainPow_one] at hdom
    exact hdom⟩
  change shiftB1CLM v = β • v
  ext n
  rw [shiftB1CLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hv_even : ∀ j : ℕ, v (2 * j) = 0 := fun j ↦ by
      cases j with
      | zero => exact creatOp_apply_zero _
      | succ r =>
        change creatOp _ ((2 * r + 1) + 1) = 0
        rw [creatOp_apply_succ, superCoherentVec_apply_odd, mul_zero]
    rw [← two_mul, show 2 * k + 2 = 2 * (k + 1) by omega, hv_even (k + 1), hv_even k,
      mul_zero, mul_zero]
  · have h2 : 2 * k + 1 + 2 = (2 * k + 2) + 1 := by omega
    dsimp only [v]
    rw [h2, creatOp_apply_succ, creatOp_apply_succ]
    have hshift := congrArg (fun f : ell2 ↦ f (2 * k)) (shiftB0CLM_superCoherentVec β hβ)
    rw [shiftB0CLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hshift
    have hcalc : (Real.sqrt ((((2 * k + 1 : ℕ) : ℝ) + 1) / (((2 * k + 1 : ℕ) : ℝ) + 2)) : ℂ) *
        (Real.sqrt (((2 * k + 2 : ℕ) : ℝ) + 1) : ℂ) =
        (Real.sqrt ((2 * k : ℝ) + 1) : ℂ) *
          (Real.sqrt ((((2 * k : ℕ) : ℝ) + 2) / (((2 * k : ℕ) : ℝ) + 1)) : ℂ) := by
      have hreal : Real.sqrt ((((2 * k + 1 : ℕ) : ℝ) + 1) / (((2 * k + 1 : ℕ) : ℝ) + 2)) *
          Real.sqrt (((2 * k + 2 : ℕ) : ℝ) + 1) =
          Real.sqrt ((2 * k : ℝ) + 1) *
            Real.sqrt ((((2 * k : ℕ) : ℝ) + 2) / (((2 * k : ℕ) : ℝ) + 1)) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1; push_cast
        field_simp [show (2 * (k : ℝ) + 1 + 2) ≠ 0 by positivity,
          show (2 * (k : ℝ) + 1) ≠ 0 by positivity]
        ring
      exact_mod_cast hreal
    calc (Real.sqrt ((((2 * k + 1 : ℕ) : ℝ) + 1) / (((2 * k + 1 : ℕ) : ℝ) + 2)) : ℂ) *
            ((Real.sqrt (((2 * k + 2 : ℕ) : ℝ) + 1) : ℂ) * superCoherentVec β hβ (2 * k + 2))
        = ((Real.sqrt ((((2 * k + 1 : ℕ) : ℝ) + 1) / (((2 * k + 1 : ℕ) : ℝ) + 2)) : ℂ) *
            (Real.sqrt (((2 * k + 2 : ℕ) : ℝ) + 1) : ℂ)) * superCoherentVec β hβ (2 * k + 2) :=
          by ring
      _ = (Real.sqrt ((2 * k : ℝ) + 1) : ℂ) *
            ((Real.sqrt ((((2 * k : ℕ) : ℝ) + 2) / (((2 * k : ℕ) : ℝ) + 1)) : ℂ) *
              superCoherentVec β hβ (2 * k + 2)) := by rw [hcalc, mul_assoc]
      _ = (Real.sqrt ((2 * k : ℝ) + 1) : ℂ) * (β * superCoherentVec β hβ (2 * k)) := by
            rw [hshift]
      _ = β * ((Real.sqrt (((2 * k : ℕ) : ℝ) + 1) : ℂ) * superCoherentVec β hβ (2 * k)) := by
            push_cast; ring

/-- Generic helper: if `φ` is an eigenvector of `A` with real eigenvalue `β ∈ (0, 1)`, then
`φ ∈ D(log A)` and `(log A) φ = (Real.log β) • φ`. -/
theorem opLog_eigenvector_real {A : ell2 →ₗ.[ℂ] ell2} {φ : ell2} {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hdom : φ ∈ A.domain) (heig : A ⟨φ, hdom⟩ = (β : ℂ) • φ) :
    ∃ h : φ ∈ (opLog A).domain, opLog A ⟨φ, h⟩ = (Real.log β : ℂ) • φ := by
  have h1sub : ∀ k : ℕ, ∃ hk : φ ∈ ((oneSubOp A).pow k).domain,
      (oneSubOp A).pow k ⟨φ, hk⟩ = (((1 - β) ^ k : ℝ) : ℂ) • φ := by
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top, ?_⟩
      simp only [pow_zero, Complex.ofReal_one, one_smul]; rfl
    | succ k ih =>
      obtain ⟨hk, hkeq⟩ := ih
      have h1 : φ ∈ (oneSubOp A).domain := by rw [oneSubOp_domain]; exact hdom
      have h1val : oneSubOp A ⟨φ, h1⟩ = ((1 - β : ℝ) : ℂ) • φ := by
        rw [show (⟨φ, h1⟩ : (oneSubOp A).domain) = ⟨φ, by simp [hdom]⟩ from rfl,
          oneSubOp_apply A ⟨φ, hdom⟩, heig]
        calc φ - (β : ℂ) • φ = (1 : ℂ) • φ - (β : ℂ) • φ := by rw [one_smul]
          _ = ((1 : ℂ) - (β : ℂ)) • φ := (sub_smul (1 : ℂ) (β : ℂ) φ).symm
          _ = ((1 - β : ℝ) : ℂ) • φ := by push_cast; rfl
      have hmem : φ ∈ ((oneSubOp A).pow (k + 1)).domain := by
        rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
        exact ⟨h1, h1val ▸ ((oneSubOp A).domainPow k).smul_mem _ hk⟩
      refine ⟨hmem, ?_⟩
      rw [LinearPMap.pow_succ_apply]
      have hstep : (⟨oneSubOp A ⟨φ, h1⟩, LinearPMap.apply_mem_domainPow hmem⟩ :
          ((oneSubOp A).pow k).domain) = ((1 - β : ℝ) : ℂ) • ⟨φ, hk⟩ := Subtype.ext h1val
      rw [hstep, ((oneSubOp A).pow k).map_smul, hkeq, smul_smul]
      congr 1; push_cast; rw [pow_succ']
  have hdom_all : ∀ k : ℕ, φ ∈ ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp A).pow (k + 1)).domain :=
    fun k ↦ (h1sub (k + 1)).1
  have hlog : HasSum (fun k : ℕ ↦ -(((k + 1 : ℕ) : ℝ)⁻¹) * (1 - β) ^ (k + 1)) (Real.log β) := by
    have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 - β)
      (by rw [abs_of_pos (by linarith)]; linarith)
    rw [show 1 - (1 - β) = β by ring] at h
    have hneg := h.neg
    rw [neg_neg] at hneg
    refine hneg.congr_fun fun k ↦ ?_
    push_cast; ring
  have htend : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
      ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp A).pow (k + 1)) ⟨φ, hdom_all k⟩)
      atTop (𝓝 ((Real.log β : ℂ) • φ)) := by
    have hcongr : ∀ K : ℕ, ∑ k ∈ Finset.range K,
        ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp A).pow (k + 1)) ⟨φ, hdom_all k⟩ =
        (((∑ k ∈ Finset.range K, -(((k + 1 : ℕ) : ℝ)⁻¹) * (1 - β) ^ (k + 1) : ℝ) : ℂ)) • φ := by
      intro K
      rw [Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp A).pow (k + 1) ⟨φ, (h1sub (k + 1)).1⟩ = _
      rw [(h1sub (k + 1)).2, smul_smul]
      congr 1; push_cast; ring
    simp_rw [hcongr]
    exact ((Complex.continuous_ofReal.tendsto (Real.log β)).comp hlog.tendsto_sum_nat).smul_const φ
  refine ⟨⟨hdom_all, (Real.log β : ℂ) • φ, htend⟩, opSeries_apply_eq hdom_all htend⟩

/-- **Lemma 4.2 (`\label{super}`, Part 1)**: for `0 < β < 1`,
`e^{β (a*)² / 2} Ω ∈ D(log((a*)⁻¹ a))` and
`log((a*)⁻¹ a) e^{β (a*)² / 2} Ω = (log β) e^{β (a*)² / 2} Ω`. -/
theorem opLog_opB0_superCoherentVec {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    ∃ h : superCoherentVec (β : ℂ) (norm_ofReal_lt_one_of_mem_Ioo h0 h1) ∈ (opLog opB0).domain,
      opLog opB0 ⟨superCoherentVec (β : ℂ) (norm_ofReal_lt_one_of_mem_Ioo h0 h1), h⟩ =
        (Real.log β : ℂ) • superCoherentVec (β : ℂ) (norm_ofReal_lt_one_of_mem_Ioo h0 h1) := by
  have hβ := norm_ofReal_lt_one_of_mem_Ioo h0 h1
  have hdom : superCoherentVec (β : ℂ) hβ ∈ opB0.domain := by
    rw [mem_opB0_domain_iff]
    refine ⟨?_, superCoherentVec_apply_odd (β : ℂ) hβ 0⟩
    rw [mem_annihOp_domain_iff]
    have hcreat := superCoherent_mem_creatOp_pow_domain (β : ℂ) hβ 1
    rw [LinearPMap.pow_domain, LinearPMap.domainPow_one, mem_creatOp_domain_iff] at hcreat
    exact hcreat
  refine opLog_eigenvector_real h0 h1 hdom ?_
  ext n
  rw [opB0_apply hdom n]
  exact congrArg (fun f : ell2 ↦ f n) (shiftB0CLM_superCoherentVec (β : ℂ) hβ)

theorem subspaceS0_le_opLog_opB0_domain : subspaceS0 ≤ (opLog opB0).domain := by
  refine Submodule.span_le.mpr ?_
  rintro v ⟨β, h0, h1, rfl⟩
  exact (opLog_opB0_superCoherentVec h0 h1).1

/-- **Lemma 4.2 (`\label{super}`, Part 2)**: for `0 < β < 1`,
`a* e^{β (a*)² / 2} Ω ∈ D(log(a (a*)⁻¹))` and
`log(a (a*)⁻¹) (a* e^{β (a*)² / 2} Ω) = (log β) (a* e^{β (a*)² / 2} Ω)`. -/
theorem opLog_opB1_creatOp_superCoherentVec {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    let hβ := norm_ofReal_lt_one_of_mem_Ioo h0 h1
    let v := creatOp ⟨superCoherentVec (β : ℂ) hβ, by
      have hdom := superCoherent_mem_creatOp_pow_domain (β : ℂ) hβ 1
      rw [LinearPMap.pow_domain, LinearPMap.domainPow_one] at hdom
      exact hdom⟩
    ∃ h : v ∈ (opLog opB1).domain,
      opLog opB1 ⟨v, h⟩ = (Real.log β : ℂ) • v := by
  intro hβ v
  have hdom : v ∈ opB1.domain := by
    rw [mem_opB1_domain_iff]
    exact creatOp_apply_zero _
  refine opLog_eigenvector_real h0 h1 hdom ?_
  ext n
  rw [opB1_apply hdom n]
  exact congrArg (fun f : ell2 ↦ f n) (shiftB1CLM_creatOp_superCoherentVec (β : ℂ) hβ)

theorem subspaceS1_le_opLog_opB1_domain : subspaceS1 ≤ (opLog opB1).domain := by
  refine Submodule.span_le.mpr ?_
  rintro v ⟨β, h0, h1, rfl⟩
  exact (opLog_opB1_creatOp_superCoherentVec h0 h1).1

/-- **Lemma 4.3 (Part 1)**: `(-∞, 0)` lies in the point spectrum of `log((a*)⁻¹ a)`, so
`log((a*)⁻¹ a)` is unbounded. -/
theorem not_isBoundedOp_opLog_opB0 : ¬ IsBoundedOp (opLog opB0) := by
  rintro ⟨C, hC0, hC⟩
  let r : ℝ := -(C + 1)
  let β : ℝ := Real.exp r
  have hβ0 : 0 < β := Real.exp_pos r
  have hβ1 : β < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hβ := norm_ofReal_lt_one_of_mem_Ioo hβ0 hβ1
  obtain ⟨hmem, heig⟩ := opLog_opB0_superCoherentVec hβ0 hβ1
  have hbound := hC ⟨superCoherentVec (β : ℂ) hβ, hmem⟩
  rw [heig, norm_smul, Complex.norm_real, Real.log_exp, Real.norm_eq_abs,
    abs_of_neg (by linarith : r < 0)] at hbound
  have hne : superCoherentVec (β : ℂ) hβ ≠ 0 := by
    intro hz
    have h0 := congrArg (fun f : ell2 ↦ f 0) hz
    have hv0 : superCoherentVec (β : ℂ) hβ 0 = 1 := by
      simpa using superCoherentVec_apply_even (β : ℂ) hβ 0
    rw [hv0] at h0; exact one_ne_zero h0
  have hpos : 0 < ‖superCoherentVec (β : ℂ) hβ‖ := norm_pos_iff.mpr hne
  nlinarith

/-- **Lemma 4.3 (Part 2)**: `(-∞, 0)` lies in the point spectrum of `log(a (a*)⁻¹)`, so
`log(a (a*)⁻¹)` is unbounded. -/
theorem not_isBoundedOp_opLog_opB1 : ¬ IsBoundedOp (opLog opB1) := by
  rintro ⟨C, hC0, hC⟩
  let r : ℝ := -(C + 1)
  let β : ℝ := Real.exp r
  have hβ0 : 0 < β := Real.exp_pos r
  have hβ1 : β < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hβ := norm_ofReal_lt_one_of_mem_Ioo hβ0 hβ1
  let v := creatOp ⟨superCoherentVec (β : ℂ) hβ, by
    have hdom := superCoherent_mem_creatOp_pow_domain (β : ℂ) hβ 1
    rw [LinearPMap.pow_domain, LinearPMap.domainPow_one] at hdom
    exact hdom⟩
  obtain ⟨hmem, heig⟩ := opLog_opB1_creatOp_superCoherentVec hβ0 hβ1
  have hbound := hC ⟨v, hmem⟩
  rw [heig, norm_smul, Complex.norm_real, Real.log_exp, Real.norm_eq_abs,
    abs_of_neg (by linarith : r < 0)] at hbound
  have hne : v ≠ 0 := by
    intro hz
    have h1 := congrArg (fun f : ell2 ↦ f 1) hz
    have hv1 : v 1 = 1 := by
      dsimp only [v]
      rw [creatOp_apply_succ]
      have hv0 : superCoherentVec (β : ℂ) hβ 0 = 1 := by
        simpa using superCoherentVec_apply_even (β : ℂ) hβ 0
      simp [hv0]
    rw [hv1] at h1; exact one_ne_zero h1
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hne
  nlinarith

/-- Parity containment `D(S_0) ⊂ ℓ²_e` (Section 4.1, line 869). -/
theorem opS0_domain_le_ell2Even : opS0.domain ≤ ell2Even := by
  intro φ hφ k
  change φ ∈ (opLog opB0).domain at hφ
  obtain ⟨hdom, _, _⟩ := hφ
  have hall : ∀ m : ℕ, ∀ ψ : ell2, ψ ∈ ((oneSubOp opB0).pow (m + 1)).domain →
      ψ (2 * m + 1) = 0 := by
    intro m
    induction m with
    | zero =>
      intro ψ hψ
      rw [LinearPMap.pow_domain, LinearPMap.domainPow_one, oneSubOp_domain] at hψ
      exact (mem_opB0_domain_iff.mp hψ).2
    | succ m ih =>
      intro ψ hψ
      have h1sub : ψ ∈ (oneSubOp opB0).domain :=
        LinearPMap.domainPow_succ_le_domain (oneSubOp opB0) (m + 1) hψ
      have h1 : ψ ∈ opB0.domain := by rwa [oneSubOp_domain] at h1sub
      have hnext : oneSubOp opB0 ⟨ψ, h1sub⟩ ∈ ((oneSubOp opB0).pow (m + 1)).domain :=
        LinearPMap.apply_mem_domainPow hψ
      have hzero := ih (oneSubOp opB0 ⟨ψ, h1sub⟩) hnext
      have hprev : ψ (2 * m + 1) = 0 := ih ψ
        (LinearPMap.domainPow_antitone (oneSubOp opB0) (show m + 1 ≤ m + 2 by omega) hψ)
      rw [show (⟨ψ, h1sub⟩ : (oneSubOp opB0).domain) = ⟨ψ, by simp [h1]⟩ from rfl,
        oneSubOp_apply opB0 ⟨ψ, h1⟩, lp.coeFn_sub, Pi.sub_apply, hprev, zero_sub,
        neg_eq_zero, opB0_apply h1, shiftB0CLM_apply] at hzero
      have hs : (Real.sqrt ((((2 * m + 1 : ℕ) : ℝ) + 2) / (((2 * m + 1 : ℕ) : ℝ) + 1)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
      have hres := (mul_eq_zero.mp hzero).resolve_left hs
      simpa [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega] using hres
  exact hall k φ (hdom k)

/-- Parity containment `D(S_1) ⊂ ℓ²_o` (Section 4.1, line 869). -/
theorem opS1_domain_le_ell2Odd : opS1.domain ≤ ell2Odd := by
  intro φ hφ k
  change φ ∈ (opLog opB1).domain at hφ
  obtain ⟨hdom, _, _⟩ := hφ
  have hall : ∀ m : ℕ, ∀ ψ : ell2, ψ ∈ ((oneSubOp opB1).pow (m + 1)).domain →
      ψ (2 * m) = 0 := by
    intro m
    induction m with
    | zero =>
      intro ψ hψ
      rw [LinearPMap.pow_domain, LinearPMap.domainPow_one, oneSubOp_domain] at hψ
      exact mem_opB1_domain_iff.mp hψ
    | succ m ih =>
      intro ψ hψ
      have h1sub : ψ ∈ (oneSubOp opB1).domain :=
        LinearPMap.domainPow_succ_le_domain (oneSubOp opB1) (m + 1) hψ
      have h1 : ψ ∈ opB1.domain := by rwa [oneSubOp_domain] at h1sub
      have hnext : oneSubOp opB1 ⟨ψ, h1sub⟩ ∈ ((oneSubOp opB1).pow (m + 1)).domain :=
        LinearPMap.apply_mem_domainPow hψ
      have hzero := ih (oneSubOp opB1 ⟨ψ, h1sub⟩) hnext
      have hprev : ψ (2 * m) = 0 := ih ψ
        (LinearPMap.domainPow_antitone (oneSubOp opB1) (show m + 1 ≤ m + 2 by omega) hψ)
      rw [show (⟨ψ, h1sub⟩ : (oneSubOp opB1).domain) = ⟨ψ, by simp [h1]⟩ from rfl,
        oneSubOp_apply opB1 ⟨ψ, h1⟩, lp.coeFn_sub, Pi.sub_apply, hprev, zero_sub,
        neg_eq_zero, opB1_apply h1, shiftB1CLM_apply] at hzero
      have hs : (Real.sqrt ((((2 * m : ℕ) : ℝ) + 1) / (((2 * m : ℕ) : ℝ) + 2)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
      have hres := (mul_eq_zero.mp hzero).resolve_left hs
      simpa [show 2 * (m + 1) = 2 * m + 2 by omega] using hres
  exact hall k φ (hdom k)

/-- `D(S_0) ∩ D(S_1) = {0}` and hence `D(S_0 + S_1) = {0}` (Section 4.1, lines 869–871). -/
theorem opS0_domain_inf_opS1_domain_eq_bot : opS0.domain ⊓ opS1.domain = ⊥ := by
  rw [eq_bot_iff]
  rintro φ ⟨h0, h1⟩
  rw [Submodule.mem_bot]
  have hE := opS0_domain_le_ell2Even h0
  have hO := opS1_domain_le_ell2Odd h1
  ext n
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]; exact hO k
  · exact hE k

end Papers.arxiv_2404_12286

end
