module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fumio Hiroshima, Noriaki Teranishi,
   "Conjugate Operators of 1D-harmonic Oscillator", arXiv:2404.12286 (v3),
   https://arxiv.org/abs/2404.12286. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2404_12286.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder

/-!
# Foundations: Kennard Inequality, Operator Identities, Shift Spectra, and Phase Domain

Formalization of Proposition 1.4, Sections 2.2–2.3, Lemma 2.2 (`\label{el}`), and Lemma 3.2
(`\label{ng}`) of Fumio Hiroshima and Noriaki Teranishi,
*Conjugate Operators of 1D-harmonic Oscillator* (`arXiv:2404.12286v3`).

## Main declarations

- `expVal`, `stdDev`, `kennard_inequality`: Proposition 1.4 (Kennard uncertainty inequality).
- `numberOp_xi`, `annihOp_xi_zero`, `annihOp_xi_succ`, `creatOp_xi`, `ell2Fin_dense`,
  `annihOp_eq_leftShift_sqrtN`, `creatOp_eq_sqrtN_rightShift`, `opComp_creatOp_annihOp`,
  `opComp_annihOp_creatOp`, `ker_annihOp`, `ker_creatOp`, `rightShift_comp_leftShift_apply`,
  `opComm_numberOp_rightShift_pow`, `opComm_numberOp_leftShift_pow`,
  `wienerItoU_harmonicOscillator1D`, `wienerItoU_posOp_hermiteFunctionLp`,
  `mem_l2Even_iff_wienerItoU`, `mem_l2Odd_iff_wienerItoU`: Sections 2.2–2.3 identities.
- `shiftEigenvector`, `leftShift_shiftEigenvector`, `diagRightShift_pow_vacuum_mem`,
  `diagRightShift_pow_vacuum_apply`, `spectrum_leftShift`, `spectrum_rightShift`,
  `pointSpectrum_leftShift`, `pointSpectrum_rightShift`: Lemma 2.2 (`\label{el}`) and
  shift eigenvectors (`\label{al}`, `\label{teranishi}`).
- `opLog_annihOp_domain_inf_ell2Fin`, `opLog_creatOp_domain_eq_bot`, `phaseOp_domain_eq_bot`:
  Lemma 3.2 (`\label{ng}`).

## Source correspondence

Corresponds to `CAOT2.tex` (`arXiv:2404.12286v3`):
Proposition 1.4 (lines 236–249), Sections 2.2–2.3 (lines 409–558), Lemma 2.2 (`\label{el}`,
lines 518–535), and Lemma 3.2 (`\label{ng}`, lines 590–613).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2404_12286

/-! ### 1. Proposition 1.4: Kennard Uncertainty Inequality -/

section Kennard

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Expectation value `⟨X⟩_ψ = ⟪ψ, X ψ⟫` of an operator `X` in state `ψ ∈ D(X)`. -/
@[expose]
def expVal (X : H →ₗ.[ℂ] H) (ψ : H) (hψ : ψ ∈ X.domain) : ℂ :=
  ⟪ψ, X ⟨ψ, hψ⟩⟫_ℂ

/-- Standard deviation `σ_X(ψ) = ‖(X - ⟨X⟩_ψ 1) ψ‖` of `X` in state `ψ ∈ D(X)`. -/
@[expose]
def stdDev (X : H →ₗ.[ℂ] H) (ψ : H) (hψ : ψ ∈ X.domain) : ℝ :=
  ‖X ⟨ψ, hψ⟩ - expVal X ψ hψ • ψ‖

/-- **Proposition 1.4 (Kennard inequality)**: For self-adjoint operators `A, B` on a Hilbert space
`H` and any unit vector `ψ ∈ D(AB) ∩ D(BA) ∩ D(A) ∩ D(B)`,
`σ_A(ψ) σ_B(ψ) ≥ (1 / 2) |⟪ψ, [A, B] ψ⟫|`. -/
theorem kennard_inequality {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {ψ : H} (hψ1 : ‖ψ‖ = 1) (hψAB : ψ ∈ (opComm A B).domain)
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    (1 / 2 : ℝ) * ‖⟪ψ, opComm A B ⟨ψ, hψAB⟩⟫_ℂ‖ ≤ stdDev A ψ hψA * stdDev B ψ hψB := by
  set a : ℂ := expVal A ψ hψA
  set b : ℂ := expVal B ψ hψB
  set u : H := A ⟨ψ, hψA⟩ - a • ψ
  set v : H := B ⟨ψ, hψB⟩ - b • ψ
  have ha_real : conj a = a := by
    change conj ⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ = ⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ
    rw [inner_conj_symm]
    exact hA.isFormalAdjoint ⟨ψ, hψA⟩ ⟨ψ, hψA⟩
  have hb_real : conj b = b := by
    change conj ⟪ψ, B ⟨ψ, hψB⟩⟫_ℂ = ⟪ψ, B ⟨ψ, hψB⟩⟫_ℂ
    rw [inner_conj_symm]
    exact hB.isFormalAdjoint ⟨ψ, hψB⟩ ⟨ψ, hψB⟩
  have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ1]; simp
  obtain ⟨⟨hψB', hBψA⟩, ⟨hψA', hAψB⟩⟩ := mem_opComm_domain_iff.mp hψAB
  have hAB : ⟪A ⟨ψ, hψA⟩, B ⟨ψ, hψB⟩⟫_ℂ = ⟪ψ, A ⟨B ⟨ψ, hψB'⟩, hBψA⟩⟫_ℂ :=
    hA.isFormalAdjoint ⟨ψ, hψA⟩ ⟨B ⟨ψ, hψB'⟩, hBψA⟩
  have hBA : ⟪B ⟨ψ, hψB⟩, A ⟨ψ, hψA⟩⟫_ℂ = ⟪ψ, B ⟨A ⟨ψ, hψA'⟩, hAψB⟩⟫_ℂ :=
    hB.isFormalAdjoint ⟨ψ, hψB⟩ ⟨A ⟨ψ, hψA'⟩, hAψB⟩
  have hAψ : ⟪A ⟨ψ, hψA⟩, ψ⟫_ℂ = a := by
    rw [← inner_conj_symm]; exact ha_real
  have hBψ : ⟪B ⟨ψ, hψB⟩, ψ⟫_ℂ = b := by
    rw [← inner_conj_symm]; exact hb_real
  have hψA_ip : ⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ = a := rfl
  have hψB_ip : ⟪ψ, B ⟨ψ, hψB⟩⟫_ℂ = b := rfl
  have huv : ⟪u, v⟫_ℂ = ⟪A ⟨ψ, hψA⟩, B ⟨ψ, hψB⟩⟫_ℂ - a * b := by
    dsimp only [u, v]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, hψψ, hAψ, hψB_ip, ha_real]
    ring
  have hvu : ⟪v, u⟫_ℂ = ⟪B ⟨ψ, hψB⟩, A ⟨ψ, hψA⟩⟫_ℂ - a * b := by
    dsimp only [u, v]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, hψψ, hBψ, hψA_ip, hb_real]
    ring
  have hcomm : ⟪ψ, opComm A B ⟨ψ, hψAB⟩⟫_ℂ = ⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ := by
    have hval : opComm A B ⟨ψ, hψAB⟩ = A ⟨B ⟨ψ, hψB'⟩, hBψA⟩ - B ⟨A ⟨ψ, hψA'⟩, hAψB⟩ := rfl
    rw [hval, inner_sub_right, ← hAB, ← hBA, huv, hvu]
    ring
  have hcs : ‖⟪u, v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
  have htri : ‖⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ‖ ≤ 2 * (‖u‖ * ‖v‖) := by
    calc ‖⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ‖
        ≤ ‖⟪u, v⟫_ℂ‖ + ‖⟪v, u⟫_ℂ‖ := norm_sub_le _ _
      _ = ‖⟪u, v⟫_ℂ‖ + ‖⟪u, v⟫_ℂ‖ := by rw [norm_inner_symm]
      _ ≤ 2 * (‖u‖ * ‖v‖) := by linarith
  rw [hcomm]
  change (1 / 2 : ℝ) * ‖⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ‖ ≤ ‖u‖ * ‖v‖
  linarith

end Kennard

/-! ### 2. Basis Actions, Polar Decompositions, Shift Commutators, and Wiener–Itô Intertwining -/

section BasicActions

theorem xi_mem_numberOp_domain (n : ℕ) : xi n ∈ numberOp.domain :=
  MeasureTheory.lpDiagonalOp_single_mem (fun k : ℕ ↦ (k : ℂ)) n 1

@[simp]
theorem numberOp_xi (n : ℕ) : numberOp ⟨xi n, xi_mem_numberOp_domain n⟩ = (n : ℂ) • xi n :=
  MeasureTheory.lpDiagonalOp_single (fun k : ℕ ↦ (k : ℂ)) n 1

theorem mem_numberOp_domain_iff {φ : ell2} :
    φ ∈ numberOp.domain ↔ Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖φ n‖ ^ 2 := by
  rw [numberOp_def, MeasureTheory.lpDiagonalOp_domain,
    MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
  simp

@[simp]
theorem numberOp_apply (φ : numberOp.domain) (n : ℕ) : numberOp φ n = (n : ℂ) * φ.1 n :=
  rfl

theorem ell2Fin_dense : Dense (ell2Fin : Set ell2) := by
  intro φ
  refine mem_closure_of_tendsto (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) φ)
    (Eventually.of_forall fun s ↦ ?_)
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  have hsingle : lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (φ n) = φ n • xi n := by
    ext k; simp [xi_apply, lp.single_apply, Pi.single_apply]
  rw [hsingle]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

theorem mem_annihOp_domain_iff {φ : ell2} :
    φ ∈ annihOp.domain ↔ Summable fun n : ℕ ↦ (n : ℝ) * ‖φ n‖ ^ 2 := by
  rw [annihOp_def, opComp_domain, mem_opCompDomain_iff]
  have hsq : ∀ n : ℕ, ‖(Real.sqrt (n + 1 : ℝ) : ℂ)‖ ^ 2 = (n + 1 : ℝ) := fun n ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  constructor
  · rintro ⟨_, h⟩
    rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable] at h
    have h' : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖φ (n + 1)‖ ^ 2 := by
      refine h.congr fun n ↦ ?_
      change ‖(Real.sqrt (n + 1 : ℝ) : ℂ)‖ ^ 2 * ‖φ (n + 1)‖ ^ 2 = _
      rw [hsq]; push_cast; rfl
    exact (summable_nat_add_iff 1).mp h'
  · intro h
    refine ⟨Submodule.mem_top, ?_⟩
    rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
    have h' := (summable_nat_add_iff 1).mpr h
    refine h'.congr fun n ↦ ?_
    change ((n + 1 : ℕ) : ℝ) * ‖φ (n + 1)‖ ^ 2 = ‖(Real.sqrt (n + 1 : ℝ) : ℂ)‖ ^ 2 * ‖φ (n + 1)‖ ^ 2
    rw [hsq]; push_cast; rfl

theorem mem_creatOp_domain_iff {φ : ell2} :
    φ ∈ creatOp.domain ↔ Summable fun n : ℕ ↦ (n : ℝ) * ‖φ n‖ ^ 2 := by
  rw [creatOp_def, opComp_domain, mem_opCompDomain_iff]
  have hsq : ∀ n : ℕ, ‖(Real.sqrt (n + 1 : ℝ) : ℂ)‖ ^ 2 = (n + 1 : ℝ) := fun n ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  constructor
  · rintro ⟨h, _⟩
    rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable] at h
    refine h.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rw [hsq]; nlinarith [sq_nonneg ‖φ n‖]
  · intro h
    refine ⟨?_, Submodule.mem_top⟩
    rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
    have hadd : (fun n : ℕ ↦ ‖(Real.sqrt (n + 1 : ℝ) : ℂ)‖ ^ 2 * ‖φ n‖ ^ 2) =
        fun n : ℕ ↦ (n : ℝ) * ‖φ n‖ ^ 2 + ‖φ n‖ ^ 2 := by ext n; rw [hsq]; ring
    rw [hadd]
    exact h.add (ell2_summable_norm_sq φ)

@[simp]
theorem annihOp_apply (φ : annihOp.domain) (n : ℕ) :
    annihOp φ n = (Real.sqrt (n + 1 : ℝ) : ℂ) * φ.1 (n + 1) :=
  rfl

@[simp]
theorem creatOp_apply_zero (φ : creatOp.domain) : creatOp φ 0 = 0 :=
  rfl

@[simp]
theorem creatOp_apply_succ (φ : creatOp.domain) (n : ℕ) :
    creatOp φ (n + 1) = (Real.sqrt (n + 1 : ℝ) : ℂ) * φ.1 n :=
  rfl

theorem xi_mem_annihOp_domain (n : ℕ) : xi n ∈ annihOp.domain := by
  rw [mem_annihOp_domain_iff]
  refine summable_of_ne_finset_zero (s := {n}) fun k hk ↦ ?_
  simp only [Finset.mem_singleton] at hk
  simp [xi_apply, hk]

theorem xi_mem_creatOp_domain (n : ℕ) : xi n ∈ creatOp.domain :=
  mem_creatOp_domain_iff.mpr (mem_annihOp_domain_iff.mp (xi_mem_annihOp_domain n))

@[simp]
theorem annihOp_xi_zero : annihOp ⟨xi 0, xi_mem_annihOp_domain 0⟩ = 0 := by
  ext n; simp [xi_apply]

@[simp]
theorem annihOp_xi_succ (n : ℕ) :
    annihOp ⟨xi (n + 1), xi_mem_annihOp_domain (n + 1)⟩ =
      (Real.sqrt (n + 1 : ℝ) : ℂ) • xi n := by
  ext k
  simp only [annihOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, xi_apply]
  by_cases h : k = n
  · subst h; simp
  · simp [h]

@[simp]
theorem creatOp_xi (n : ℕ) :
    creatOp ⟨xi n, xi_mem_creatOp_domain n⟩ = (Real.sqrt (n + 1 : ℝ) : ℂ) • xi (n + 1) := by
  ext k
  cases k with
  | zero =>
    rw [creatOp_apply_zero, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, xi_apply]
    simp
  | succ m =>
    simp only [creatOp_apply_succ, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, xi_apply]
    by_cases h : m = n
    · subst h; simp
    · simp [h]

/-- Polar decomposition `a = L √N` (Section 2.3). -/
theorem annihOp_eq_leftShift_sqrtN :
    annihOp = opComp (leftShift.toLinearMap.toPMap ⊤)
      (diagOp fun n : ℕ ↦ (Real.sqrt (n : ℝ) : ℂ)) := by
  have hdom : annihOp.domain =
      (opComp (leftShift.toLinearMap.toPMap ⊤)
        (diagOp fun n : ℕ ↦ (Real.sqrt (n : ℝ) : ℂ))).domain := by
    ext φ
    rw [mem_annihOp_domain_iff, opComp_domain, mem_opCompDomain_iff]
    simp only [MeasureTheory.lpDiagonalOp_domain,
      MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
    have hsq : ∀ n : ℕ, ‖(Real.sqrt (n : ℝ) : ℂ)‖ ^ 2 = (n : ℝ) := fun n ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    simp_rw [hsq]
    exact ⟨fun h ↦ ⟨h, Submodule.mem_top⟩, fun h ↦ h.1⟩
  refine LinearPMap.ext hdom fun φ h1 h2 ↦ ?_
  ext n
  change (Real.sqrt (n + 1 : ℝ) : ℂ) * φ (n + 1) =
    (Real.sqrt (((n + 1 : ℕ) : ℝ)) : ℂ) * φ (n + 1)
  push_cast; rfl

/-- Polar decomposition `a* = √N L*` (Section 2.3). -/
theorem creatOp_eq_sqrtN_rightShift :
    creatOp = opComp (diagOp fun n : ℕ ↦ (Real.sqrt (n : ℝ) : ℂ))
      (rightShift.toLinearMap.toPMap ⊤) := by
  have hdom : creatOp.domain =
      (opComp (diagOp fun n : ℕ ↦ (Real.sqrt (n : ℝ) : ℂ))
        (rightShift.toLinearMap.toPMap ⊤)).domain := by
    ext φ
    rw [mem_creatOp_domain_iff, opComp_domain, mem_opCompDomain_iff]
    simp only [MeasureTheory.lpDiagonalOp_domain,
      MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
    have hsq : ∀ n : ℕ, ‖(Real.sqrt (n : ℝ) : ℂ)‖ ^ 2 = (n : ℝ) := fun n ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    simp_rw [hsq]
    constructor
    · intro h
      refine ⟨Submodule.mem_top, ?_⟩
      change Summable fun n : ℕ ↦ (n : ℝ) * ‖rightShift φ n‖ ^ 2
      rw [← summable_nat_add_iff 1]
      simp only [rightShift_apply_succ]
      have hadd : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖φ n‖ ^ 2) =
          fun n : ℕ ↦ (n : ℝ) * ‖φ n‖ ^ 2 + ‖φ n‖ ^ 2 := by ext n; push_cast; ring
      rw [hadd]; exact h.add (ell2_summable_norm_sq φ)
    · rintro ⟨_, h⟩
      change Summable fun n : ℕ ↦ (n : ℝ) * ‖rightShift φ n‖ ^ 2 at h
      rw [← summable_nat_add_iff 1] at h
      simp only [rightShift_apply_succ] at h
      exact h.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ by
        push_cast; nlinarith [sq_nonneg ‖φ n‖]
  refine LinearPMap.ext hdom fun φ h1 h2 ↦ ?_
  ext n
  cases n with
  | zero =>
    rw [creatOp_apply_zero,
      opComp_apply (mem_opCompDomain_iff.mp h2).1 (mem_opCompDomain_iff.mp h2).2,
      MeasureTheory.lpDiagonalOp_apply]
    simp
  | succ m =>
    change (Real.sqrt (m + 1 : ℝ) : ℂ) * φ m =
      (Real.sqrt (((m + 1 : ℕ) : ℝ)) : ℂ) * φ m
    push_cast; rfl

/-- `a* a = N` on `ℓ²(ℕ)` (Section 2.3). -/
theorem opComp_creatOp_annihOp : opComp creatOp annihOp = numberOp := by
  have hdom : (opComp creatOp annihOp).domain = numberOp.domain := by
    ext φ
    rw [opComp_domain, mem_opCompDomain_iff, mem_numberOp_domain_iff]
    constructor
    · rintro ⟨ha, hca⟩
      rw [mem_creatOp_domain_iff] at hca
      have hshift : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * ‖φ (n + 1)‖ ^ 2 := by
        have h1 : Summable fun n : ℕ ↦ (n : ℝ) * ((n + 1 : ℝ) * ‖φ (n + 1)‖ ^ 2) := by
          refine hca.congr fun n ↦ ?_
          rw [annihOp_apply, norm_mul, mul_pow, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
        have h2 : Summable fun n : ℕ ↦ (n + 1 : ℝ) * ‖φ (n + 1)‖ ^ 2 := by
          rw [mem_annihOp_domain_iff, ← summable_nat_add_iff 1] at ha
          exact ha.congr fun n ↦ by push_cast; rfl
        exact (h1.add h2).congr fun n ↦ by push_cast; ring
      exact (summable_nat_add_iff 1).mp hshift
    · intro hN
      have ha : φ ∈ annihOp.domain := by
        rw [mem_annihOp_domain_iff]
        exact hN.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ by
          have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
            rcases n with _ | m
            · simp
            · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
          exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)
      refine ⟨ha, ?_⟩
      rw [mem_creatOp_domain_iff]
      have hN1 := (summable_nat_add_iff 1).mpr hN
      refine hN1.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
      rw [annihOp_apply, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg ‖φ (n + 1)‖]
  refine LinearPMap.ext hdom fun φ h1 h2 ↦ ?_
  ext n
  cases n with
  | zero =>
    rw [opComp_apply (mem_opCompDomain_iff.mp h1).1 (mem_opCompDomain_iff.mp h1).2,
      creatOp_apply_zero, numberOp_apply]
    simp
  | succ m =>
    change (Real.sqrt (m + 1 : ℝ) : ℂ) * ((Real.sqrt (m + 1 : ℝ) : ℂ) * φ (m + 1)) =
      ((m + 1 : ℕ) : ℂ) * φ (m + 1)
    rw [← mul_assoc]
    have hsq : (Real.sqrt (m + 1 : ℝ) : ℂ) * (Real.sqrt (m + 1 : ℝ) : ℂ) = ((m + 1 : ℕ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
    rw [hsq]

/-- `a a* = N + 1` on `ℓ²(ℕ)` (Section 2.3). -/
theorem opComp_annihOp_creatOp :
    opComp annihOp creatOp = diagOp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)) := by
  have hdom : (opComp annihOp creatOp).domain =
      (diagOp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ))).domain := by
    ext φ
    rw [opComp_domain, mem_opCompDomain_iff, MeasureTheory.lpDiagonalOp_domain,
      MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
    have hnorm : ∀ n : ℕ, ‖((n + 1 : ℕ) : ℂ)‖ ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 := fun n ↦ by
      rw [Complex.norm_natCast]
    simp_rw [hnorm]
    constructor
    · rintro ⟨hc, hac⟩
      rw [mem_annihOp_domain_iff, ← summable_nat_add_iff 1] at hac
      refine hac.congr fun n ↦ ?_
      rw [creatOp_apply_succ, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
      push_cast; ring
    · intro hN
      have hc : φ ∈ creatOp.domain := by
        rw [mem_creatOp_domain_iff]
        exact hN.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ by
          have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
          exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)
      refine ⟨hc, ?_⟩
      rw [mem_annihOp_domain_iff, ← summable_nat_add_iff 1]
      refine hN.congr fun n ↦ ?_
      rw [creatOp_apply_succ, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
      push_cast; ring
  refine LinearPMap.ext hdom fun φ h1 h2 ↦ ?_
  ext n
  change (Real.sqrt (n + 1 : ℝ) : ℂ) * ((Real.sqrt (n + 1 : ℝ) : ℂ) * φ n) =
    ((n + 1 : ℕ) : ℂ) * φ n
  rw [← mul_assoc]
  have hsq : (Real.sqrt (n + 1 : ℝ) : ℂ) * (Real.sqrt (n + 1 : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
  rw [hsq]

/-- `ker a = ℂ · Ω` (Section 2.3). -/
theorem ker_annihOp :
    {φ : ell2 | ∃ h : φ ∈ annihOp.domain, annihOp ⟨φ, h⟩ = 0} =
      (Submodule.span ℂ {vacuum} : Set ell2) := by
  ext φ
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨h, h0⟩
    refine ⟨φ 0, ?_⟩
    ext k
    cases k with
    | zero => simp [vacuum_eq_xi_zero]
    | succ m =>
      have hm : annihOp ⟨φ, h⟩ m = 0 := by rw [h0]; rfl
      rw [annihOp_apply] at hm
      have hs : (Real.sqrt (m + 1 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < m + 1)).ne'
      have hfm : φ (m + 1) = 0 := (mul_eq_zero.mp hm).resolve_left hs
      simp [vacuum_eq_xi_zero, xi_apply, hfm]
  · rintro ⟨c, rfl⟩
    rw [vacuum_eq_xi_zero]
    refine ⟨annihOp.domain.smul_mem c (xi_mem_annihOp_domain 0), ?_⟩
    change annihOp (c • ⟨xi 0, xi_mem_annihOp_domain 0⟩) = 0
    rw [annihOp.map_smul, annihOp_xi_zero, smul_zero]

/-- `ker a* = {0}` (Section 2.3). -/
theorem ker_creatOp :
    {φ : ell2 | ∃ h : φ ∈ creatOp.domain, creatOp ⟨φ, h⟩ = 0} = {0} := by
  ext φ
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, h0⟩
    ext n
    have hn : creatOp ⟨φ, h⟩ (n + 1) = 0 := by rw [h0]; rfl
    rw [creatOp_apply_succ] at hn
    have hs : (Real.sqrt (n + 1 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < n + 1)).ne'
    exact (mul_eq_zero.mp hn).resolve_left hs
  · rintro rfl
    exact ⟨creatOp.domain.zero_mem, creatOp.map_zero⟩

/-- `L* L = 1 - P_{Ω}` (Section 2.3). -/
theorem rightShift_comp_leftShift_apply (φ : ell2) :
    rightShift (leftShift φ) = φ - ⟪vacuum, φ⟫_ℂ • vacuum := by
  ext n
  cases n with
  | zero =>
    rw [rightShift_apply_zero, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, vacuum_eq_xi_zero, inner_xi_apply, xi_apply]
    simp
  | succ m =>
    rw [rightShift_apply_succ, leftShift_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, vacuum_eq_xi_zero, inner_xi_apply, xi_apply]
    simp

/-- `[N, (L*)^k] ⊂ k (L*)^k` (Section 2.3). -/
theorem rightShift_pow_mem_numberOp_domain {k : ℕ} {φ : ell2} (hφ : φ ∈ numberOp.domain) :
    (rightShift ^ k) φ ∈ numberOp.domain := by
  rw [mem_numberOp_domain_iff] at hφ ⊢
  rw [← summable_nat_add_iff k]
  have hbound : Summable fun n : ℕ ↦ 2 * ((n : ℝ) ^ 2 * ‖φ n‖ ^ 2) +
      2 * (k : ℝ) ^ 2 * ‖φ n‖ ^ 2 :=
    (hφ.mul_left 2).add ((ell2_summable_norm_sq φ).mul_left (2 * (k : ℝ) ^ 2))
  refine hbound.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  rw [rightShift_pow_apply]
  have hle : k ≤ n + k := Nat.le_add_left k n
  simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
  push_cast
  have hsq : ((n : ℝ) + (k : ℝ)) ^ 2 ≤ 2 * (n : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((n : ℝ) - (k : ℝ))]
  nlinarith [sq_nonneg ‖φ n‖]

theorem opComm_numberOp_rightShift_pow (k : ℕ) {φ : ell2} (hφ : φ ∈ numberOp.domain) :
    numberOp ⟨(rightShift ^ k) φ, rightShift_pow_mem_numberOp_domain hφ⟩ -
      (rightShift ^ k) (numberOp ⟨φ, hφ⟩) = (k : ℂ) • (rightShift ^ k) φ := by
  ext n
  simp only [lp.coeFn_sub, Pi.sub_apply, numberOp_apply, rightShift_pow_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · have hcast : ((n - k : ℕ) : ℂ) = (n : ℂ) - (k : ℂ) := by rw [Nat.cast_sub h]
    rw [hcast]; ring
  · ring

/-- `[N, L^k] ⊂ -k L^k` (Section 2.3). -/
theorem leftShift_pow_mem_numberOp_domain {k : ℕ} {φ : ell2} (hφ : φ ∈ numberOp.domain) :
    (leftShift ^ k) φ ∈ numberOp.domain := by
  rw [mem_numberOp_domain_iff] at hφ ⊢
  have hshift := (summable_nat_add_iff k).mpr hφ
  refine hshift.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  rw [leftShift_pow_apply]
  have hle : (n : ℝ) ^ 2 ≤ ((n + k : ℕ) : ℝ) ^ 2 := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

theorem opComm_numberOp_leftShift_pow (k : ℕ) {φ : ell2} (hφ : φ ∈ numberOp.domain) :
    numberOp ⟨(leftShift ^ k) φ, leftShift_pow_mem_numberOp_domain hφ⟩ -
      (leftShift ^ k) (numberOp ⟨φ, hφ⟩) = (-(k : ℂ)) • (leftShift ^ k) φ := by
  ext n
  simp only [lp.coeFn_sub, Pi.sub_apply, numberOp_apply, leftShift_pow_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul]
  push_cast; ring

/-- Wiener–Itô intertwining of the 1D harmonic oscillator `2N + 1 = -d²/dx² + x²`. -/
theorem wienerItoU_harmonicOscillator1D :
    TauCeti.harmonicOscillator1D =
      LinearPMap.unitaryConj wienerItoU.symm (diagOp fun n : ℕ ↦ ((2 * n + 1 : ℝ) : ℂ)) :=
  TauCeti.harmonicOscillator1D_def

/-- Position operator action on Hermite functions:
`q v_n = √((n + 1)/2) v_{n+1} + √(n/2) v_{n-1}`. -/
theorem hermiteFunctionLp_mem_posOp_domain (n : ℕ) :
    TauCeti.hermiteFunctionLp ℂ n ∈ posOp.domain := by
  rw [posOp_def, MeasureTheory.l2MultOp_domain, MeasureTheory.mem_l2MultOpDomain_iff]
  set rhs : L2R :=
    (Real.sqrt (((n : ℝ) + 1) / 2) : ℂ) • TauCeti.hermiteFunctionLp ℂ (n + 1) +
      (Real.sqrt ((n : ℝ) / 2) : ℂ) • TauCeti.hermiteFunctionLp ℂ (n - 1)
  refine (Lp.memLp rhs).ae_eq ?_
  filter_upwards [Lp.coeFn_add ((Real.sqrt (((n : ℝ) + 1) / 2) : ℂ) •
      TauCeti.hermiteFunctionLp ℂ (n + 1))
      ((Real.sqrt ((n : ℝ) / 2) : ℂ) • TauCeti.hermiteFunctionLp ℂ (n - 1)),
    Lp.coeFn_smul (Real.sqrt (((n : ℝ) + 1) / 2) : ℂ) (TauCeti.hermiteFunctionLp ℂ (n + 1)),
    Lp.coeFn_smul (Real.sqrt ((n : ℝ) / 2) : ℂ) (TauCeti.hermiteFunctionLp ℂ (n - 1)),
    TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n,
    TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) (n + 1),
    TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) (n - 1)] with x hadd hs1 hs2 hn hns hnp
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hs1 hs2
  rw [hadd, hs1, hs2, hn, hns, hnp]
  change (Real.sqrt (((n : ℝ) + 1) / 2) : ℂ) * (TauCeti.hermiteFunction (n + 1) x : ℂ) +
      (Real.sqrt ((n : ℝ) / 2) : ℂ) * (TauCeti.hermiteFunction (n - 1) x : ℂ) =
    (x : ℂ) * (TauCeti.hermiteFunction n x : ℂ)
  exact_mod_cast (TauCeti.mul_hermiteFunction n x).symm

theorem wienerItoU_posOp_hermiteFunctionLp (n : ℕ) :
    wienerItoU (posOp ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_posOp_domain n⟩) =
      phiOp ⟨xi n, ⟨xi_mem_annihOp_domain n, xi_mem_creatOp_domain n⟩⟩ := by
  have hpos : posOp ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_posOp_domain n⟩ =
      (Real.sqrt (((n : ℝ) + 1) / 2) : ℂ) • TauCeti.hermiteFunctionLp ℂ (n + 1) +
        (Real.sqrt ((n : ℝ) / 2) : ℂ) • TauCeti.hermiteFunctionLp ℂ (n - 1) := by
    apply Lp.ext
    filter_upwards [MeasureTheory.l2MultOp_apply_ae volume (fun x : ℝ ↦ (x : ℂ))
        ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_posOp_domain n⟩,
      Lp.coeFn_add ((Real.sqrt (((n : ℝ) + 1) / 2) : ℂ) • TauCeti.hermiteFunctionLp ℂ (n + 1))
        ((Real.sqrt ((n : ℝ) / 2) : ℂ) • TauCeti.hermiteFunctionLp ℂ (n - 1)),
      Lp.coeFn_smul (Real.sqrt (((n : ℝ) + 1) / 2) : ℂ) (TauCeti.hermiteFunctionLp ℂ (n + 1)),
      Lp.coeFn_smul (Real.sqrt ((n : ℝ) / 2) : ℂ) (TauCeti.hermiteFunctionLp ℂ (n - 1)),
      TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n,
      TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) (n + 1),
      TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) (n - 1)] with x hM hadd hs1 hs2 hn hns hnp
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hs1 hs2
    change (MeasureTheory.l2MultOp volume (fun x : ℝ ↦ (x : ℂ))
        ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_posOp_domain n⟩ : L2R) x = _
    rw [hM, hadd, hs1, hs2, hn, hns, hnp]
    simp only [Complex.coe_algebraMap]
    exact_mod_cast TauCeti.mul_hermiteFunction n x
  rw [hpos, map_add, map_smul, map_smul, wienerItoU_hermiteFunctionLp,
    wienerItoU_hermiteFunctionLp]
  change _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (annihOp ⟨xi n, xi_mem_annihOp_domain n⟩ + creatOp ⟨xi n, xi_mem_creatOp_domain n⟩)
  rw [creatOp_xi]
  cases n with
  | zero =>
    rw [annihOp_xi_zero]
    simp only [Nat.cast_zero, zero_add, zero_div, Real.sqrt_zero, Complex.ofReal_zero, zero_smul,
      add_zero, smul_smul]
    congr 1
    exact_mod_cast (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, mul_one] :
      Real.sqrt (1 / 2) = (Real.sqrt 2)⁻¹ * Real.sqrt 1)
  | succ m =>
    rw [annihOp_xi_succ, smul_add, smul_smul, smul_smul, add_comm]
    simp only [Nat.add_sub_cancel]
    congr 2
    · exact_mod_cast (by
        rw [Real.sqrt_div (by positivity), div_eq_inv_mul]
        push_cast; rfl :
        Real.sqrt (((m + 1 : ℕ) : ℝ) / 2) = (Real.sqrt 2)⁻¹ * Real.sqrt ((m : ℝ) + 1))
    · exact_mod_cast (by
        rw [Real.sqrt_div (by positivity), div_eq_inv_mul] :
        Real.sqrt ((((m + 1 : ℕ) : ℝ) + 1) / 2) =
          (Real.sqrt 2)⁻¹ * Real.sqrt (((m + 1 : ℕ) : ℝ) + 1))

private lemma wienerItoU_l2Reflect_apply (f : L2R) (k : ℕ) :
    wienerItoU (TauCeti.l2Reflect f) k = (-1 : ℂ) ^ k * wienerItoU f k := by
  rw [wienerItoU_apply, wienerItoU_apply]
  have h1 : ⟪TauCeti.hermiteFunctionLp ℂ k, TauCeti.l2Reflect f⟫_ℂ =
      ⟪TauCeti.l2Reflect (TauCeti.hermiteFunctionLp ℂ k), f⟫_ℂ := by
    have h := TauCeti.l2Reflect.inner_map_map (TauCeti.l2Reflect (TauCeti.hermiteFunctionLp ℂ k)) f
    simpa only [TauCeti.l2Reflect_involutive] using h
  rw [h1, TauCeti.l2Reflect_hermiteFunctionLp, inner_smul_left]
  have hconj : conj ((-1 : ℂ) ^ k) = (-1 : ℂ) ^ k := by rw [map_pow, map_neg, map_one]
  rw [hconj]

/-- Parity characterization: `f ∈ L²_e(ℝ) ↔ U f ∈ ℓ²_e`. -/
theorem mem_l2Even_iff_wienerItoU (f : L2R) : f ∈ l2Even ↔ wienerItoU f ∈ ell2Even := by
  constructor
  · intro hf n
    have h1 := wienerItoU_l2Reflect_apply f (2 * n + 1)
    change TauCeti.l2Reflect f = f at hf
    rw [hf] at h1
    have hneg : (-1 : ℂ) ^ (2 * n + 1) = -1 := by simp [pow_add, pow_mul]
    rw [hneg] at h1
    have h2 : (2 : ℂ) * wienerItoU f (2 * n + 1) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · intro hU
    change TauCeti.l2Reflect f = f
    apply wienerItoU.injective
    ext k
    rw [wienerItoU_l2Reflect_apply f k]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : (-1 : ℂ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
      rw [h1, one_mul]
    · rw [hU m, mul_zero]

/-- Parity characterization: `f ∈ L²_o(ℝ) ↔ U f ∈ ℓ²_o`. -/
theorem mem_l2Odd_iff_wienerItoU (f : L2R) : f ∈ l2Odd ↔ wienerItoU f ∈ ell2Odd := by
  constructor
  · intro hf n
    have h1 := wienerItoU_l2Reflect_apply f (2 * n)
    change TauCeti.l2Reflect f = -f at hf
    rw [hf, map_neg] at h1
    have hpos : (-1 : ℂ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
    rw [hpos, one_mul] at h1
    change -(wienerItoU f (2 * n)) = wienerItoU f (2 * n) at h1
    have h2 : (2 : ℂ) * wienerItoU f (2 * n) = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · intro hU
    change TauCeti.l2Reflect f = -f
    apply wienerItoU.injective
    ext k
    rw [wienerItoU_l2Reflect_apply f k, map_neg]
    change (-1 : ℂ) ^ k * wienerItoU f k = -(wienerItoU f k)
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, hU m, mul_zero, neg_zero]
    · have hneg : (-1 : ℂ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
      rw [hneg, neg_one_mul]

end BasicActions

/-! ### 3. Shift Eigenvectors and Lemma 2.2 (`\label{el}`) -/

section ShiftSpectra

/-- The eigenvector `e^{α N L*} Ω = (1, α, α², ...)` of `L` for `|α| < 1` (eq. `\label{al}`). -/
@[expose]
def shiftEigenvector (α : ℂ) (hα : ‖α‖ < 1) : ell2 :=
  mkEll2 (fun n : ℕ ↦ α ^ n) (by
    have h : Summable fun n : ℕ ↦ (‖α‖ ^ 2) ^ n :=
      summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith [norm_nonneg α])
    exact h.congr fun n ↦ by rw [norm_pow, ← pow_mul, ← pow_mul, mul_comm 2 n])

@[simp]
theorem shiftEigenvector_apply (α : ℂ) (hα : ‖α‖ < 1) (n : ℕ) :
    shiftEigenvector α hα n = α ^ n :=
  rfl

theorem shiftEigenvector_ne_zero (α : ℂ) (hα : ‖α‖ < 1) : shiftEigenvector α hα ≠ 0 := by
  intro h
  have h0 : shiftEigenvector α hα 0 = (0 : ell2) 0 := congrArg (fun f : ell2 ↦ f 0) h
  simp at h0

theorem leftShift_shiftEigenvector (α : ℂ) (hα : ‖α‖ < 1) :
    leftShift (shiftEigenvector α hα) = α • shiftEigenvector α hα := by
  ext n
  simp [pow_succ']

/-- Iterated action `(f_N (L*)^k)^m Ω = (∏_{j=1}^m f(j k)) ξ_{m k}` (eq. `\label{teranishi}`). -/
theorem diagRightShift_pow_vacuum_mem (f : ℕ → ℂ) (k m : ℕ) :
    vacuum ∈ ((opComp (diagOp f) ((rightShift ^ k).toLinearMap.toPMap ⊤)).pow m).domain := by
  have hgen : ∀ n : ℕ,
      xi n ∈ ((opComp (diagOp f) ((rightShift ^ k).toLinearMap.toPMap ⊤)).pow m).domain := by
    induction m with
    | zero =>
      intro n; rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top
    | succ m ih =>
      intro n
      rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
      have h1 : (rightShift ^ k) (xi n) = xi (n + k) := by
        ext j
        rw [rightShift_pow_apply, xi_apply, xi_apply]
        by_cases hkj : k ≤ j
        · simp only [hkj, ↓reduceIte]
          by_cases hEq : j - k = n <;> simp [hEq, show (j = n + k) ↔ (j - k = n) by omega]
        · simp [hkj, show j ≠ n + k by omega]
      have hdom1 : xi n ∈ (opComp (diagOp f) ((rightShift ^ k).toLinearMap.toPMap ⊤)).domain := by
        rw [opComp_domain, mem_opCompDomain_iff]
        refine ⟨Submodule.mem_top, ?_⟩
        change (rightShift ^ k) (xi n) ∈ (diagOp f).domain
        rw [h1]
        exact MeasureTheory.lpDiagonalOp_single_mem f (n + k) 1
      refine ⟨hdom1, ?_⟩
      have hval : opComp (diagOp f) ((rightShift ^ k).toLinearMap.toPMap ⊤) ⟨xi n, hdom1⟩ =
          f (n + k) • xi (n + k) := by
        ext j
        change f j * (rightShift ^ k) (xi n) j = _
        rw [h1, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, xi_apply]
        split_ifs with h
        · subst h; ring
        · ring
      rw [hval]
      exact ((opComp (diagOp f) ((rightShift ^ k).toLinearMap.toPMap ⊤)).domainPow m).smul_mem _
        (ih (n + k))
  exact hgen 0

theorem diagRightShift_pow_vacuum_apply (f : ℕ → ℂ) (k m : ℕ) :
    (opComp (diagOp f) ((rightShift ^ k).toLinearMap.toPMap ⊤)).pow m
      ⟨vacuum, diagRightShift_pow_vacuum_mem f k m⟩ =
      (∏ j ∈ Finset.range m, f ((j + 1) * k)) • xi (m * k) := by
  have hgen : ∀ n : ℕ, ∃ h :
      xi n ∈ ((opComp (diagOp f) ((rightShift ^ k).toLinearMap.toPMap ⊤)).pow m).domain,
      (opComp (diagOp f) ((rightShift ^ k).toLinearMap.toPMap ⊤)).pow m ⟨xi n, h⟩ =
        (∏ j ∈ Finset.range m, f (n + (j + 1) * k)) • xi (n + m * k) := by
    induction m with
    | zero =>
      intro n
      refine ⟨by rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top, ?_⟩
      simp only [Finset.range_zero, Finset.prod_empty, one_smul, zero_mul, add_zero]
      rfl
    | succ m ih =>
      intro n
      obtain ⟨hnext, hnextEq⟩ := ih (n + k)
      have h1 : (rightShift ^ k) (xi n) = xi (n + k) := by
        ext j
        rw [rightShift_pow_apply, xi_apply, xi_apply]
        by_cases hkj : k ≤ j
        · simp only [hkj, ↓reduceIte]
          by_cases hEq : j - k = n <;> simp [hEq, show (j = n + k) ↔ (j - k = n) by omega]
        · simp [hkj, show j ≠ n + k by omega]
      have hdom1 : xi n ∈ (opComp (diagOp f) ((rightShift ^ k).toLinearMap.toPMap ⊤)).domain := by
        rw [opComp_domain, mem_opCompDomain_iff]
        refine ⟨Submodule.mem_top, ?_⟩
        change (rightShift ^ k) (xi n) ∈ (diagOp f).domain
        rw [h1]; exact MeasureTheory.lpDiagonalOp_single_mem f (n + k) 1
      have hval : opComp (diagOp f) ((rightShift ^ k).toLinearMap.toPMap ⊤) ⟨xi n, hdom1⟩ =
          f (n + k) • xi (n + k) := by
        ext j
        change f j * (rightShift ^ k) (xi n) j = _
        rw [h1, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, xi_apply]
        split_ifs with h
        · subst h; ring
        · ring
      have hmem : xi n ∈ ((opComp (diagOp f)
          ((rightShift ^ k).toLinearMap.toPMap ⊤)).pow (m + 1)).domain := by
        rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
        exact ⟨hdom1, hval ▸ ((opComp (diagOp f)
          ((rightShift ^ k).toLinearMap.toPMap ⊤)).domainPow m).smul_mem _ hnext⟩
      refine ⟨hmem, ?_⟩
      rw [LinearPMap.pow_succ_apply]
      have hstep : (⟨opComp (diagOp f) ((rightShift ^ k).toLinearMap.toPMap ⊤) ⟨xi n, hdom1⟩,
          LinearPMap.apply_mem_domainPow hmem⟩ :
          ((opComp (diagOp f) ((rightShift ^ k).toLinearMap.toPMap ⊤)).pow m).domain) =
          f (n + k) • ⟨xi (n + k), hnext⟩ := Subtype.ext hval
      rw [hstep, ((opComp (diagOp f) ((rightShift ^ k).toLinearMap.toPMap ⊤)).pow m).map_smul,
        hnextEq, smul_smul]
      have hidx : n + k + m * k = n + (m + 1) * k := by ring
      rw [hidx]
      congr 1
      rw [Finset.prod_range_succ']
      simp only [zero_add, one_mul, mul_comm (f (n + k))]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1; ring
  obtain ⟨_, h0⟩ := hgen 0
  simpa [vacuum_eq_xi_zero] using h0

/-- **Lemma 2.2 (`\label{el}`, point spectrum of `L`)**: `σ_p(L) = 𝔻`. -/
theorem pointSpectrum_leftShift :
    {α : ℂ | ∃ φ : ell2, φ ≠ 0 ∧ leftShift φ = α • φ} = Metric.ball (0 : ℂ) 1 := by
  ext α
  simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
  constructor
  · rintro ⟨φ, hφ0, hL⟩
    have hcoord : ∀ n : ℕ, φ n = α ^ n * φ 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 : leftShift φ n = (α • φ) n := congrArg (fun f : ell2 ↦ f n) hL
        rw [leftShift_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ih] at h1
        rw [h1, pow_succ']
        ring
    have hφ0_ne : φ 0 ≠ 0 := by
      intro hz
      apply hφ0; ext n; rw [hcoord n, hz, mul_zero]; rfl
    have hsumm : Summable fun n : ℕ ↦ (‖α‖ ^ 2) ^ n * ‖φ 0‖ ^ 2 := by
      refine (ell2_summable_norm_sq φ).congr fun n ↦ ?_
      rw [hcoord n, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
    have hgeom : Summable fun n : ℕ ↦ (‖α‖ ^ 2) ^ n := by
      have hmul := hsumm.mul_right ((‖φ 0‖ ^ 2)⁻¹)
      have hpos : ‖φ 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hφ0_ne)
      exact hmul.congr fun n ↦ by field_simp [hpos]
    have htend := hgeom.tendsto_atTop_zero
    by_contra hge
    push Not at hge
    have h1 : ∀ n : ℕ, (1 : ℝ) ≤ (‖α‖ ^ 2) ^ n := fun n ↦ one_le_pow₀ (by nlinarith)
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto' htend h1
    linarith
  · intro hα
    exact ⟨shiftEigenvector α hα, shiftEigenvector_ne_zero α hα, leftShift_shiftEigenvector α hα⟩

/-- **Lemma 2.2 (`\label{el}`, point spectrum of `L*`)**: `σ_p(L*) = ∅`. -/
theorem pointSpectrum_rightShift :
    {α : ℂ | ∃ φ : ell2, φ ≠ 0 ∧ rightShift φ = α • φ} = ∅ := by
  ext α
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro φ hφ0 hR
  apply hφ0
  by_cases hα : α = 0
  · subst hα
    ext n
    have h1 : rightShift φ (n + 1) = ((0 : ℂ) • φ) (n + 1) :=
      congrArg (fun f : ell2 ↦ f (n + 1)) hR
    simpa using h1
  · ext n
    induction n with
    | zero =>
      have h0 : rightShift φ 0 = (α • φ) 0 := congrArg (fun f : ell2 ↦ f 0) hR
      simp only [rightShift_apply_zero, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left hα
    | succ m ih =>
      have hm : rightShift φ (m + 1) = (α • φ) (m + 1) :=
        congrArg (fun f : ell2 ↦ f (m + 1)) hR
      simp only [rightShift_apply_succ, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hm
      rw [ih] at hm
      exact (mul_eq_zero.mp hm.symm).resolve_left hα

/-- **Lemma 2.2 (`\label{el}`, spectrum of `L`)**: `σ(L) = closedBall 0 1`. -/
theorem spectrum_leftShift : spectrum ℂ leftShift = Metric.closedBall (0 : ℂ) 1 := by
  apply Set.Subset.antisymm
  · refine (spectrum.subset_closedBall_norm_mul leftShift).trans ?_
    refine Metric.closedBall_subset_closedBall ?_
    rw [norm_leftShift, one_mul]
    exact ContinuousLinearMap.norm_id_le
  · rw [← closure_ball (0 : ℂ) one_ne_zero]
    refine (spectrum.isClosed leftShift).closure_subset_iff.mpr ?_
    intro α hα
    rw [Metric.mem_ball, dist_zero_right] at hα
    rw [spectrum.mem_iff]
    intro hunit
    obtain ⟨u, hu⟩ := hunit
    have h0 : (algebraMap ℂ (ell2 →L[ℂ] ell2) α - leftShift) (shiftEigenvector α hα) = 0 := by
      simp [Algebra.algebraMap_eq_smul_one, leftShift_shiftEigenvector α hα]
    have h1 : (↑u⁻¹ : ell2 →L[ℂ] ell2)
        ((algebraMap ℂ (ell2 →L[ℂ] ell2) α - leftShift) (shiftEigenvector α hα)) = 0 := by
      rw [h0, map_zero]
    rw [← hu, ← mul_apply_eq_comp, Units.inv_mul] at h1
    exact shiftEigenvector_ne_zero α hα h1

/-- **Lemma 2.2 (`\label{el}`, spectrum of `L*`)**: `σ(L*) = closedBall 0 1`. -/
theorem spectrum_rightShift : spectrum ℂ rightShift = Metric.closedBall (0 : ℂ) 1 := by
  have hadj_mul : ∀ A B : ell2 →L[ℂ] ell2,
      ContinuousLinearMap.adjoint (A * B) =
        ContinuousLinearMap.adjoint B * ContinuousLinearMap.adjoint A := fun A B ↦
    ContinuousLinearMap.adjoint_comp A B
  have hadj_one : ContinuousLinearMap.adjoint (1 : ell2 →L[ℂ] ell2) = 1 :=
    ContinuousLinearMap.adjoint_id
  have hadj : ∀ α : ℂ, α ∈ spectrum ℂ rightShift ↔ conj α ∈ spectrum ℂ leftShift := by
    intro α
    simp only [spectrum.mem_iff]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨u, hu⟩
      refine ⟨⟨ContinuousLinearMap.adjoint u.1, ContinuousLinearMap.adjoint u.inv,
        by rw [← hadj_mul, u.inv_val, hadj_one], by rw [← hadj_mul, u.val_inv, hadj_one]⟩, ?_⟩
      change ContinuousLinearMap.adjoint u.1 = _
      rw [hu, map_sub, ← rightShift_adjoint, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, map_smulₛₗ, hadj_one]
    · rintro ⟨u, hu⟩
      refine ⟨⟨ContinuousLinearMap.adjoint u.1, ContinuousLinearMap.adjoint u.inv,
        by rw [← hadj_mul, u.inv_val, hadj_one], by rw [← hadj_mul, u.val_inv, hadj_one]⟩, ?_⟩
      change ContinuousLinearMap.adjoint u.1 = _
      rw [hu, map_sub, ← leftShift_adjoint, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, map_smulₛₗ, hadj_one]
      simp
  ext α
  rw [hadj α, spectrum_leftShift]
  simp [Metric.mem_closedBall]

end ShiftSpectra

/-! ### 4. Lemma 3.2 (`\label{ng}`): Triviality of Phase Operator Domains -/

section PhaseDomain

private lemma oneSub_annihOp_pow_coord (m : ℕ) :
    ∀ k : ℕ, ∀ ψ : ell2, (∀ j > m, ψ j = 0) →
      ∀ h : ψ ∈ ((oneSubOp annihOp).pow k).domain,
        ((oneSubOp annihOp).pow k ⟨ψ, h⟩) m = ψ m ∧
        (∀ j > m, ((oneSubOp annihOp).pow k ⟨ψ, h⟩) j = 0) := by
  intro k
  induction k with
  | zero => intro ψ hsupp _; exact ⟨rfl, hsupp⟩
  | succ k ih =>
    intro ψ hsupp h
    have h1 : ψ ∈ (oneSubOp annihOp).domain := LinearPMap.domainPow_succ_le_domain _ k h
    have hstep : oneSubOp annihOp ⟨ψ, h1⟩ m = ψ m ∧
        ∀ j > m, oneSubOp annihOp ⟨ψ, h1⟩ j = 0 := by
      constructor
      · change ψ m - (Real.sqrt (m + 1 : ℝ) : ℂ) * ψ (m + 1) = ψ m
        rw [hsupp (m + 1) (by omega), mul_zero, sub_zero]
      · intro j hj
        change ψ j - (Real.sqrt (j + 1 : ℝ) : ℂ) * ψ (j + 1) = 0
        rw [hsupp j hj, hsupp (j + 1) (by omega), mul_zero, sub_zero]
    rw [LinearPMap.pow_succ_apply]
    have hrec := ih (oneSubOp annihOp ⟨ψ, h1⟩) hstep.2 (LinearPMap.apply_mem_domainPow h)
    exact ⟨hrec.1.trans hstep.1, hrec.2⟩

private lemma oneSub_creatOp_pow_coord (m : ℕ) :
    ∀ k : ℕ, ∀ ψ : ell2, (∀ j < m, ψ j = 0) →
      ∀ h : ψ ∈ ((oneSubOp creatOp).pow k).domain,
        ((oneSubOp creatOp).pow k ⟨ψ, h⟩) m = ψ m ∧
        (∀ j < m, ((oneSubOp creatOp).pow k ⟨ψ, h⟩) j = 0) := by
  intro k
  induction k with
  | zero => intro ψ hsupp _; exact ⟨rfl, hsupp⟩
  | succ k ih =>
    intro ψ hsupp h
    have h1 : ψ ∈ (oneSubOp creatOp).domain := LinearPMap.domainPow_succ_le_domain _ k h
    have hstep : oneSubOp creatOp ⟨ψ, h1⟩ m = ψ m ∧
        ∀ j < m, oneSubOp creatOp ⟨ψ, h1⟩ j = 0 := by
      constructor
      · cases m with
        | zero =>
          change ψ 0 - creatOp ⟨ψ, by simpa using h1⟩ 0 = ψ 0
          rw [creatOp_apply_zero, sub_zero]
        | succ r =>
          change ψ (r + 1) - (Real.sqrt (r + 1 : ℝ) : ℂ) * ψ r = ψ (r + 1)
          rw [hsupp r (by omega), mul_zero, sub_zero]
      · intro j hj
        cases j with
        | zero =>
          change ψ 0 - creatOp ⟨ψ, by simpa using h1⟩ 0 = 0
          rw [hsupp 0 hj, creatOp_apply_zero, sub_zero]
        | succ r =>
          change ψ (r + 1) - (Real.sqrt (r + 1 : ℝ) : ℂ) * ψ r = 0
          rw [hsupp (r + 1) hj, hsupp r (by omega), mul_zero, sub_zero]
    rw [LinearPMap.pow_succ_apply]
    have hrec := ih (oneSubOp creatOp ⟨ψ, h1⟩) hstep.2 (LinearPMap.apply_mem_domainPow h)
    exact ⟨hrec.1.trans hstep.1, hrec.2⟩

private lemma not_tendsto_harmonic_smul {z : ℂ} (hz : z ≠ 0) {L : ℂ} :
    ¬ Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, (-(((k + 1 : ℕ) : ℂ)⁻¹)) * z) atTop (𝓝 L) := by
  intro hL
  have hnorm : Tendsto (fun K : ℕ ↦ ‖∑ k ∈ Finset.range K, (-(((k + 1 : ℕ) : ℂ)⁻¹)) * z‖)
      atTop (𝓝 ‖L‖) := hL.norm
  have heq : ∀ K : ℕ, ‖∑ k ∈ Finset.range K, (-(((k + 1 : ℕ) : ℂ)⁻¹)) * z‖ =
      (∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ)⁻¹) * ‖z‖ := fun K ↦ by
    rw [← Finset.sum_mul, norm_mul, Finset.sum_neg_distrib, norm_neg]
    have hreal : (∑ k ∈ Finset.range K, (((k + 1 : ℕ) : ℂ)⁻¹)) =
        ((∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity)]
  simp_rw [heq] at hnorm
  have hdiv : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ)⁻¹)
      atTop (𝓝 (‖L‖ / ‖z‖)) := by
    have h1 := hnorm.div_const ‖z‖
    have hzpos : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    simpa [mul_div_cancel_right₀ _ hzpos] using h1
  have hsumm : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ :=
    ((hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) _).mpr hdiv).summable
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hsumm)

private lemma ell2Fin_bounded_support {ψ : ell2} (hψ : ψ ∈ ell2Fin) :
    ∃ M : ℕ, ∀ j > M, ψ j = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
  · rintro _ ⟨n, rfl⟩
    exact ⟨n, fun j hj ↦ by simp [xi_apply, show j ≠ n by omega]⟩
  · exact ⟨0, fun _ _ ↦ rfl⟩
  · rintro x y _ _ ⟨Mx, hMx⟩ ⟨My, hMy⟩
    exact ⟨max Mx My, fun j hj ↦ by
      rw [lp.coeFn_add, Pi.add_apply, hMx j (lt_of_le_of_lt (le_max_left _ _) hj),
        hMy j (lt_of_le_of_lt (le_max_right _ _) hj), add_zero]⟩
  · rintro c x _ ⟨Mx, hMx⟩
    exact ⟨Mx, fun j hj ↦ by rw [lp.coeFn_smul, Pi.smul_apply, hMx j hj, smul_zero]⟩

/-- **Lemma 3.2 (`\label{ng}`, Part 1)**: `D(log a) ∩ ℓ²_fin = {0}`. -/
theorem opLog_annihOp_domain_inf_ell2Fin : (opLog annihOp).domain ⊓ ell2Fin = ⊥ := by
  rw [eq_bot_iff]
  rintro ψ ⟨hlog, hfin⟩
  rw [Submodule.mem_bot]
  by_contra hne
  obtain ⟨M, hM⟩ := ell2Fin_bounded_support hfin
  have hex : ∃ n : ℕ, ψ n ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (by ext n; exact hall n)
  let s : Finset ℕ := (Finset.range (M + 1)).filter (fun n ↦ ψ n ≠ 0)
  have hsne : s.Nonempty := by
    obtain ⟨n, hn⟩ := hex
    have hnle : n ≤ M := by
      by_contra hgt; push Not at hgt; exact hn (hM n hgt)
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩⟩
  let m : ℕ := s.max' hsne
  have hm_ne : ψ m ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem s hsne)).2
  have hm_top : ∀ j > m, ψ j = 0 := by
    intro j hj
    by_cases hjM : j > M
    · exact hM j hjM
    · by_contra hj0
      have hjs : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj0⟩
      have hle : j ≤ m := Finset.le_max' s j hjs
      omega
  obtain ⟨hdom, L, hL⟩ := mem_opSeriesDomain_iff.mp hlog
  have heval : Tendsto (fun K : ℕ ↦
      (∑ k ∈ Finset.range K, ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp annihOp).pow (k + 1))
        ⟨ψ, hdom k⟩) m) atTop (𝓝 (L m)) :=
    ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 m).continuous.tendsto L).comp hL
  have hcongr : (fun K : ℕ ↦
      (∑ k ∈ Finset.range K, ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp annihOp).pow (k + 1))
        ⟨ψ, hdom k⟩) m) =
      fun K : ℕ ↦ ∑ k ∈ Finset.range K, (-(((k + 1 : ℕ) : ℂ)⁻¹)) * ψ m := by
    funext K
    rw [lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (-(((k + 1 : ℕ) : ℂ)⁻¹)) * ((oneSubOp annihOp).pow (k + 1) ⟨ψ, hdom k⟩) m = _
    rw [(oneSub_annihOp_pow_coord m (k + 1) ψ hm_top (hdom k)).1]
  rw [hcongr] at heval
  exact not_tendsto_harmonic_smul hm_ne heval

/-- **Lemma 3.2 (`\label{ng}`, Part 2)**: `D(log a*) = {0}`. -/
theorem opLog_creatOp_domain_eq_bot : (opLog creatOp).domain = ⊥ := by
  rw [eq_bot_iff]
  intro ψ hlog
  rw [Submodule.mem_bot]
  by_contra hne
  have hex : ∃ n : ℕ, ψ n ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (by ext n; exact hall n)
  classical
  let m : ℕ := Nat.find hex
  have hm_ne : ψ m ≠ 0 := Nat.find_spec hex
  have hm_bot : ∀ j < m, ψ j = 0 := fun j hj ↦ not_not.mp (Nat.find_min hex hj)
  obtain ⟨hdom, L, hL⟩ := mem_opSeriesDomain_iff.mp hlog
  have heval : Tendsto (fun K : ℕ ↦
      (∑ k ∈ Finset.range K, ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp creatOp).pow (k + 1))
        ⟨ψ, hdom k⟩) m) atTop (𝓝 (L m)) :=
    ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 m).continuous.tendsto L).comp hL
  have hcongr : (fun K : ℕ ↦
      (∑ k ∈ Finset.range K, ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp creatOp).pow (k + 1))
        ⟨ψ, hdom k⟩) m) =
      fun K : ℕ ↦ ∑ k ∈ Finset.range K, (-(((k + 1 : ℕ) : ℂ)⁻¹)) * ψ m := by
    funext K
    rw [lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (-(((k + 1 : ℕ) : ℂ)⁻¹)) * ((oneSubOp creatOp).pow (k + 1) ⟨ψ, hdom k⟩) m = _
    rw [(oneSub_creatOp_pow_coord m (k + 1) ψ hm_bot (hdom k)).1]
  rw [hcongr] at heval
  exact not_tendsto_harmonic_smul hm_ne heval

/-- **Lemma 3.2 (`\label{ng}`, Part 3)**: `D(ρ) = {0}`. -/
theorem phaseOp_domain_eq_bot : phaseOp.domain = ⊥ := by
  change (opLog annihOp).domain ⊓ (opLog creatOp).domain = ⊥
  rw [opLog_creatOp_domain_eq_bot, inf_bot_eq]

end PhaseDomain

end Papers.arxiv_2404_12286

end
