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

public import Papers.arxiv_2408_14160.ExtendedSWDefs
public import Papers.arxiv_2408_14160.ExtendedSVDefs
public import Papers.arxiv_2408_14160.Preliminaries

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rigidity of $\frac{1}{2}$-Derivations on $\widetilde{\mathfrak{so}}$ and $\mathcal{HV}$

Formalizes the two Section 2 rigidity results cited from `[yh21]` in
`main.tex` (`arXiv:2408.14160v1`, lines 402–404 and 539–541):

1. **Extended Schrödinger-Witt algebra `ExtendedSW K` (`main.tex:402-404`)**:
   * `extendedSW_homog_even_eq_zero`, `extendedSW_homog_zero_eq_smul_id`,
     `extendedSW_homog_odd_eq_zero`, `extendedSW_forall_isDeltaDerivation_inv_two`, and
     `extendedSW_not_isTransposedPoissonAlgebra`.
2. **Twisted Heisenberg-Virasoro algebra `TwistedHV K` (Theorem `tr`, `main.tex:539-541`)**:
   * `twistedHV_homog_ne_zero`, `twistedHV_homog_zero_eq_smul_id`,
     `twistedHV_forall_isDeltaDerivation_inv_two`, and `twistedHV_not_isTransposedPoissonAlgebra`.

## Source correspondence

* `main.tex` (`arXiv:2408.14160v1`, Section 2, lines 402–404 and
  Theorem `\label{tr}` at lines 539–541).

## Formalization Notes

None for these rigidity theorems.
-/

public section

namespace Papers.arxiv_2408_14160

section AlgebraicHelpers

private lemma two_smul_half_deriv {K L : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] {φ : L →ₗ[K] L} (hφ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ)
    (x y : L) : (2 : K) • φ ⁅x, y⁆ = ⁅φ x, y⁆ + ⁅x, φ y⁆ :=
  (isDeltaDerivation_inv_two_iff two_ne_zero).mp hφ x y

private lemma eq_zero_of_vir_shift_eq {K : Type*} [Field K] [CharZero K] {j : ℤ} {f : ℤ → K}
    (hf : ∀ m n : ℤ, (m + n ≠ 0 ∨ m = 1) →
      (2 : K) * ((n : K) - m) * f (m + n) = ((n : K) + j) * f n - ((m : K) + j) * f m) :
    ∀ m : ℤ, f m = 0 := by
  by_cases hj : j = 0
  · subst hj
    have hnz : ∀ n : ℤ, n ≠ 0 → f n = 0 := fun n hn ↦ by
      have h := hf 0 n (Or.inl (by omega))
      simp only [Int.cast_zero, sub_zero, zero_add, add_zero, zero_mul] at h
      have hsub : (n : K) * f n = 0 := by linear_combination h
      exact mul_eq_zero.mp hsub |>.resolve_left (Int.cast_ne_zero.mpr hn)
    intro m
    by_cases hm : m = 0
    · subst hm
      have h := hf 1 (-1) (Or.inr rfl)
      rw [hnz 1 (by omega), hnz (-1) (by omega)] at h
      have h4 : (4 : K) * f 0 = 0 := by push_cast at h; linear_combination -h
      exact mul_eq_zero.mp h4 |>.resolve_left (by norm_num)
    · exact hnz m hm
  · have hf0 : f 0 = 0 := by
      have h := hf j 0 (Or.inl (by omega))
      rw [add_zero] at h
      have h2 : (j : K) * f 0 = 0 := by push_cast at h; linear_combination -h
      exact mul_eq_zero.mp h2 |>.resolve_left (Int.cast_ne_zero.mpr hj)
    have hne : ∀ m : ℤ, m ≠ j → f m = 0 := fun m hmj ↦ by
      by_cases hm0 : m = 0
      · subst hm0; exact hf0
      · have h := hf m 0 (Or.inl (by omega))
        rw [add_zero, hf0] at h
        have hsub : ((j : K) - m) * f m = 0 := by push_cast at h; linear_combination h
        exact mul_eq_zero.mp hsub |>.resolve_left
          (sub_ne_zero.mpr fun hc ↦ hmj (Int.cast_injective hc.symm))
    intro m
    by_cases hmj : m = j
    · subst hmj
      have h := hf m (-2 * m) (Or.inl (by omega))
      rw [show m + -2 * m = -m by omega, hne (-m) (by omega), hne (-2 * m) (by omega)] at h
      have h2 : (2 * (m : K)) * f m = 0 := by push_cast at h; linear_combination h
      exact mul_eq_zero.mp h2 |>.resolve_left (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hj))
    · exact hne m hmj

private lemma eq_zero_of_act_shift_eq {K : Type*} [Field K] [CharZero K] {j : ℤ} {f : ℤ → K}
    (hf : ∀ m n : ℤ, (2 : K) * (n : K) * f (m + n) = ((n : K) + j) * f n) :
    ∀ m : ℤ, f m = 0 := by
  by_cases hj : j = 0
  · subst hj
    have hnz : ∀ n : ℤ, n ≠ 0 → f n = 0 := fun n hn ↦ by
      have h := hf 0 n
      rw [zero_add] at h
      have hsub : (n : K) * f n = 0 := by push_cast at h; linear_combination h
      exact mul_eq_zero.mp hsub |>.resolve_left (Int.cast_ne_zero.mpr hn)
    intro m
    by_cases hm : m = 0
    · subst hm
      have h := hf (-1) 1
      rw [hnz 1 (by omega)] at h
      have h2 : (2 : K) * f 0 = 0 := by push_cast at h; linear_combination h
      exact mul_eq_zero.mp h2 |>.resolve_left two_ne_zero
    · exact hnz m hm
  · have hf0 : f 0 = 0 := by
      have h := hf 0 0
      have h1 : (j : K) * f 0 = 0 := by push_cast at h; linear_combination -h
      exact mul_eq_zero.mp h1 |>.resolve_left (Int.cast_ne_zero.mpr hj)
    have hne : ∀ n : ℤ, n ≠ -j → f n = 0 := fun n hnj ↦ by
      have h := hf (-n) n
      rw [neg_add_cancel, hf0] at h
      have hsub : ((n : K) + j) * f n = 0 := by linear_combination -h
      exact mul_eq_zero.mp hsub |>.resolve_left (fun hc ↦ hnj (Int.cast_injective
        (by push_cast; exact add_eq_zero_iff_eq_neg.mp hc)))
    intro n
    by_cases hnj : n = -j
    · subst hnj
      have h := hf (-2 * j) j
      rw [hne j (by omega), show -2 * j + j = -j by omega] at h
      have h2 : (2 * (j : K)) * f (-j) = 0 := by linear_combination h
      exact mul_eq_zero.mp h2 |>.resolve_left (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hj))
    · exact hne n hnj

private lemma eq_const_of_yy_eq {K : Type*} [Field K] [CharZero K] {j : ℤ} {c : K}
    (hjc : j ≠ 0 → c = 0) {s : ℤ → K}
    (hs : ∀ m n : ℤ, (2 : K) * ((m : K) - n) * c =
      ((m : K) - n + j) * s m + ((m : K) - n - j) * s n) :
    ∀ m : ℤ, s m = c := by
  by_cases hj : j = 0
  · subst hj
    have h01 := hs 0 1; have h02 := hs 0 2; have h12 := hs 1 2
    have hs0 : s 0 = c := by
      push_cast at h01 h02 h12
      have h2 : (2 : K) * (s 0 - c) = 0 := by linear_combination h01 - h12 + (1 / 2 : K) * h02
      exact sub_eq_zero.mp (mul_eq_zero.mp h2 |>.resolve_left two_ne_zero)
    intro m
    by_cases hm : m = 0
    · subst hm; exact hs0
    · have h := hs m 0; rw [hs0] at h
      have hmul : (m : K) * (s m - c) = 0 := by push_cast at h; linear_combination -h
      exact sub_eq_zero.mp (mul_eq_zero.mp hmul |>.resolve_left (Int.cast_ne_zero.mpr hm))
  · have hc0 := hjc hj
    intro m
    have h := hs m (m - j); rw [hc0] at h
    have h2 : (2 * (j : K)) * s m = 0 := by push_cast at h; linear_combination -h
    rw [hc0]
    exact mul_eq_zero.mp h2 |>.resolve_left (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hj))

end AlgebraicHelpers

/-! ### 1. Extended Schrödinger-Witt Rigidity (`ExtendedSW K`, `main.tex:402-404`) -/

section ExtendedSWRigidity

open ExtendedSW

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private lemma eq_of_mem_swGrading_even {k : ℤ} {x : ExtendedSW K}
    (hx : x ∈ swGrading K (2 * k)) :
    x = x.modeL k • swL K k + x.modeM k • swM K k + x.modeN k • swN K k := by
  obtain ⟨hLMN, hY⟩ := mem_swGrading_iff.mp hx
  refine ExtendedSW.ext (Finsupp.ext fun m ↦ ?_) (Finsupp.ext fun m ↦ ?_)
    (Finsupp.ext fun m ↦ ?_) (Finsupp.ext fun m ↦ ?_)
  · by_cases hm : m = k <;> simp [hm, Finsupp.single_eq_of_ne, fun h ↦ (hLMN m (by omega)).1]
  · by_cases hm : m = k <;> simp [hm, Finsupp.single_eq_of_ne, fun h ↦ (hLMN m (by omega)).2.1]
  · by_cases hm : m = k <;> simp [hm, Finsupp.single_eq_of_ne, fun h ↦ (hLMN m (by omega)).2.2]
  · simp [hY m (by omega)]

omit [CharZero K] in
private lemma eq_of_mem_swGrading_odd {k : ℤ} {x : ExtendedSW K}
    (hx : x ∈ swGrading K (2 * k + 1)) :
    x = x.modeY k • swY K k := by
  obtain ⟨hLMN, hY⟩ := mem_swGrading_iff.mp hx
  refine ExtendedSW.ext (Finsupp.ext fun m ↦ ?_) (Finsupp.ext fun m ↦ ?_)
    (Finsupp.ext fun m ↦ ?_) (Finsupp.ext fun m ↦ ?_)
  · simp [(hLMN m (by omega)).1]
  · simp [(hLMN m (by omega)).2.1]
  · simp [(hLMN m (by omega)).2.2]
  · by_cases hm : m = k <;> simp [hm, Finsupp.single_eq_of_ne, fun h ↦ hY m (by omega)]

private lemma sw_homog_even_L {j : ℤ} {φ : ExtendedSW K →ₗ[K] ExtendedSW K}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (swGrading K) ((2 : K)⁻¹) (2 * j) φ)
    (n : ℤ) : φ (swL K n) = (φ (swL K n)).modeL (n + j) • swL K (n + j) +
      (φ (swL K n)).modeM (n + j) • swM K (n + j) +
      (φ (swL K n)).modeN (n + j) • swN K (n + j) := eq_of_mem_swGrading_even <| by
  rw [show 2 * (n + j) = 2 * j + 2 * n by omega]; exact hφ.map_mem (swL_mem_swGrading n)

private lemma sw_homog_even_M {j : ℤ} {φ : ExtendedSW K →ₗ[K] ExtendedSW K}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (swGrading K) ((2 : K)⁻¹) (2 * j) φ)
    (n : ℤ) : φ (swM K n) = (φ (swM K n)).modeL (n + j) • swL K (n + j) +
      (φ (swM K n)).modeM (n + j) • swM K (n + j) +
      (φ (swM K n)).modeN (n + j) • swN K (n + j) := eq_of_mem_swGrading_even <| by
  rw [show 2 * (n + j) = 2 * j + 2 * n by omega]; exact hφ.map_mem (swM_mem_swGrading n)

private lemma sw_homog_even_N {j : ℤ} {φ : ExtendedSW K →ₗ[K] ExtendedSW K}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (swGrading K) ((2 : K)⁻¹) (2 * j) φ)
    (n : ℤ) : φ (swN K n) = (φ (swN K n)).modeL (n + j) • swL K (n + j) +
      (φ (swN K n)).modeM (n + j) • swM K (n + j) +
      (φ (swN K n)).modeN (n + j) • swN K (n + j) := eq_of_mem_swGrading_even <| by
  rw [show 2 * (n + j) = 2 * j + 2 * n by omega]; exact hφ.map_mem (swN_mem_swGrading n)

private lemma sw_homog_even_Y {j : ℤ} {φ : ExtendedSW K →ₗ[K] ExtendedSW K}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (swGrading K) ((2 : K)⁻¹) (2 * j) φ)
    (n : ℤ) : φ (swY K n) = (φ (swY K n)).modeY (n + j) • swY K (n + j) :=
  eq_of_mem_swGrading_odd <| by
    rw [show 2 * (n + j) + 1 = 2 * j + (2 * n + 1) by omega]
    exact hφ.map_mem (swY_mem_swGrading n)

private lemma extendedSW_homog_even_aux {j : ℤ} {φ : ExtendedSW K →ₗ[K] ExtendedSW K}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (swGrading K) ((2 : K)⁻¹) (2 * j) φ) :
    ∃ c₀ : K, (j ≠ 0 → c₀ = 0) ∧ φ = c₀ • LinearMap.id := by
  let a : ℤ → K := fun n ↦ (φ (swL K n)).modeL (n + j)
  let b : ℤ → K := fun n ↦ (φ (swL K n)).modeM (n + j)
  let c : ℤ → K := fun n ↦ (φ (swL K n)).modeN (n + j)
  let d : ℤ → K := fun n ↦ (φ (swM K n)).modeL (n + j)
  let e : ℤ → K := fun n ↦ (φ (swM K n)).modeM (n + j)
  let f : ℤ → K := fun n ↦ (φ (swM K n)).modeN (n + j)
  let g : ℤ → K := fun n ↦ (φ (swN K n)).modeL (n + j)
  let h : ℤ → K := fun n ↦ (φ (swN K n)).modeM (n + j)
  let k : ℤ → K := fun n ↦ (φ (swN K n)).modeN (n + j)
  let s : ℤ → K := fun n ↦ (φ (swY K n)).modeY (n + j)
  have hYY : ∀ m n : ℤ,
      2 * ((m : K) - n) * d (m + n + 1) = 0 ∧
      2 * ((m : K) - n) * f (m + n + 1) = 0 ∧
      2 * ((m : K) - n) * e (m + n + 1) =
        ((m : K) - n + j) * s m + ((m : K) - n - j) * s n := fun m n ↦ by
    have hbr := two_smul_half_deriv hφ.1 (swY K m) (swY K n)
    rw [lie_swY_swY, map_smul, sw_homog_even_M hφ, sw_homog_even_Y hφ m,
      sw_homog_even_Y hφ n] at hbr
    have hL : 2 * ((m : K) - n) * d (m + n + 1) = 0 := by
      simpa [d, smul_smul, mul_assoc, show m + j + n + 1 = m + n + 1 + j by omega,
        show m + (n + j) + 1 = m + n + 1 + j by omega] using
        congrArg (fun v : ExtendedSW K ↦ v.modeL (m + n + 1 + j)) hbr
    have hN : 2 * ((m : K) - n) * f (m + n + 1) = 0 := by
      simpa [f, smul_smul, mul_assoc, show m + j + n + 1 = m + n + 1 + j by omega,
        show m + (n + j) + 1 = m + n + 1 + j by omega] using
        congrArg (fun v : ExtendedSW K ↦ v.modeN (m + n + 1 + j)) hbr
    have hM : 2 * ((m : K) - n) * e (m + n + 1) =
        ((m : K) - n + j) * s m + ((m : K) - n - j) * s n := by
      have hM0 : 2 * ((m : K) - n) * e (m + n + 1) =
          s m * (((m : K) + j) - n) + s n * ((m : K) - (n + j)) := by
        simpa [e, s, smul_smul, mul_assoc, show m + j + n + 1 = m + n + 1 + j by omega,
          show m + (n + j) + 1 = m + n + 1 + j by omega] using
          congrArg (fun v : ExtendedSW K ↦ v.modeM (m + n + 1 + j)) hbr
      linear_combination hM0
    exact ⟨hL, hN, hM⟩
  have zero_of_yy : ∀ u : ℤ → K, (∀ m n : ℤ, 2 * ((m : K) - n) * u (m + n + 1) = 0) →
      ∀ r : ℤ, u r = 0 := fun u hu r ↦ by
    have h1 := hu 0 (r - 1); have h2 := hu 1 (r - 2)
    rw [show (0 : ℤ) + (r - 1) + 1 = r by omega] at h1
    rw [show (1 : ℤ) + (r - 2) + 1 = r by omega] at h2
    have h4 : (4 : K) * u r = 0 := by push_cast at h1 h2; linear_combination h2 - h1
    exact mul_eq_zero.mp h4 |>.resolve_left (by norm_num)
  have hd : ∀ r : ℤ, d r = 0 := zero_of_yy d fun m n ↦ (hYY m n).1
  have hf : ∀ r : ℤ, f r = 0 := zero_of_yy f fun m n ↦ (hYY m n).2.1
  have hM_simp : ∀ n : ℤ, φ (swM K n) = e n • swM K (n + j) := fun n ↦ by
    rw [sw_homog_even_M hφ n, show (φ (swM K n)).modeL (n + j) = d n from rfl,
      show (φ (swM K n)).modeN (n + j) = f n from rfl, hd n, hf n, zero_smul, zero_add,
      zero_smul, add_zero]
  have hNM : ∀ m n : ℤ, 4 * e (m + n) = (n : K) * g m + 2 * k m + 2 * e n := fun m n ↦ by
    have hbr := two_smul_half_deriv hφ.1 (swN K m) (swM K n)
    rw [lie_swN_swM, map_smul, hM_simp, hM_simp, sw_homog_even_N hφ m] at hbr
    have hM0 : 2 * (2 * e (m + n)) = g m * (n : K) + k m * 2 + e n * 2 := by
      simpa [e, g, k, smul_smul, show m + j + n = m + n + j by omega,
        show m + (n + j) = m + n + j by omega] using
        congrArg (fun v : ExtendedSW K ↦ v.modeM (m + n + j)) hbr
    linear_combination hM0
  have he_lin : ∀ n : ℤ, 2 * e n = (n : K) * g 0 + 2 * k 0 := fun n ↦ by
    have h := hNM 0 n; rw [zero_add] at h; linear_combination h
  have hk_lin : ∀ m : ℤ, k m = (m : K) * g 0 + k 0 := fun m ↦ by
    have h := hNM m 0; have he1 := he_lin m; have he2 := he_lin 0; rw [add_zero] at h
    have h2 : (2 : K) * (k m - ((m : K) * g 0 + k 0)) = 0 := by
      linear_combination -h + 2 * he1 - he2
    exact sub_eq_zero.mp (mul_eq_zero.mp h2 |>.resolve_left two_ne_zero)
  have hg_const : ∀ m : ℤ, g m = g 0 := fun m ↦ by
    have h := hNM m 1; have he1 := he_lin (m + 1); have he2 := he_lin 1; have hk1 := hk_lin m
    push_cast at h he1 he2 hk1; linear_combination -h + 2 * he1 - he2 - 2 * hk1
  have hLN : ∀ m n : ℤ,
      2 * (n : K) * g (m + n) = ((n : K) + j - m) * g n ∧
      2 * (n : K) * k (m + n) = (n : K) * a m + ((n : K) + j) * k n ∧
      2 * (n : K) * h (m + n) = -2 * b m + ((n : K) + j) * h n := fun m n ↦ by
    have hbr := two_smul_half_deriv hφ.1 (swL K m) (swN K n)
    rw [lie_swL_swN, map_smul, sw_homog_even_L hφ m, sw_homog_even_N hφ n,
      sw_homog_even_N hφ (m + n)] at hbr
    have hL0 : 2 * ((n : K) * g (m + n)) = g n * ((n : K) + j - m) := by
      simpa [g, smul_smul, show m + j + n = m + n + j by omega,
        show m + (n + j) = m + n + j by omega] using
        congrArg (fun v : ExtendedSW K ↦ v.modeL (m + n + j)) hbr
    have hN0 : 2 * ((n : K) * k (m + n)) =
        a m * (n : K) + k n * ((n : K) + j) := by
      simpa [a, k, smul_smul, show m + j + n = m + n + j by omega,
        show m + (n + j) = m + n + j by omega] using
        congrArg (fun v : ExtendedSW K ↦ v.modeN (m + n + j)) hbr
    have hM0 : 2 * ((n : K) * h (m + n)) =
        -(b m * 2) + h n * ((n : K) + j) := by
      simpa [b, h, smul_smul, show m + j + n = m + n + j by omega,
        show m + (n + j) = m + n + j by omega] using
        congrArg (fun v : ExtendedSW K ↦ v.modeM (m + n + j)) hbr
    refine ⟨?_, ?_, ?_⟩
    · linear_combination hL0
    · linear_combination hN0
    · linear_combination hM0
  have hg0 : g 0 = 0 := by
    have h := (hLN (j - 1) 0).1
    rw [hg_const ((j - 1) + 0), hg_const 0] at h; push_cast at h; linear_combination -h
  have hg : ∀ m : ℤ, g m = 0 := fun m ↦ (hg_const m).trans hg0
  have hk : ∀ m : ℤ, k m = k 0 := fun m ↦ by rw [hk_lin m, hg0, mul_zero, zero_add]
  have he : ∀ n : ℤ, e n = k 0 := fun n ↦ by
    have h2 := he_lin n; rw [hg0, mul_zero, zero_add] at h2
    have h2' : (2 : K) * (e n - k 0) = 0 := by linear_combination h2
    exact sub_eq_zero.mp (mul_eq_zero.mp h2' |>.resolve_left two_ne_zero)
  have hjk0 : (j : K) * k 0 = 0 := by
    have h := (hLN 0 0).2.1; rw [hk 0] at h; linear_combination -h
  have ha : ∀ m : ℤ, a m = k 0 := fun m ↦ by
    have h := (hLN m 1).2.1
    rw [hk (m + 1), hk 1] at h; push_cast at h; linear_combination -h - hjk0
  have hc : ∀ m : ℤ, c m = 0 := fun m ↦ by
    have hbr := two_smul_half_deriv hφ.1 (swL K m) (swM K 0)
    rw [lie_swL_swM, Int.cast_zero, zero_smul, map_zero, smul_zero,
      sw_homog_even_L hφ m, hM_simp 0] at hbr
    have hM0 : 0 = c m * 2 + e 0 * (j : K) := by
      simpa [c, e, smul_smul, show m + j + 0 = m + j by omega] using
        congrArg (fun v : ExtendedSW K ↦ v.modeM (m + j)) hbr
    have he0 : e 0 = k 0 := he 0
    have h2 : (2 : K) * c m = 0 := by linear_combination -hM0 - (j : K) * he0 - hjk0
    exact mul_eq_zero.mp h2 |>.resolve_left two_ne_zero
  have hb : ∀ m : ℤ, b m = 0 := eq_zero_of_vir_shift_eq (j := j) fun m n _ ↦ by
    have hbr := two_smul_half_deriv hφ.1 (swL K m) (swL K n)
    rw [lie_swL_swL, map_smul, sw_homog_even_L hφ m, sw_homog_even_L hφ n,
      sw_homog_even_L hφ (m + n)] at hbr
    have hM0 : 2 * (((n : K) - m) * b (m + n)) =
        b m * (-(j : K) + -(m : K)) + b n * ((n : K) + j) := by
      simpa [b, smul_smul, show m + j + n = m + n + j by omega,
        show m + (n + j) = m + n + j by omega] using
        congrArg (fun v : ExtendedSW K ↦ v.modeM (m + n + j)) hbr
    linear_combination hM0
  have hh : ∀ m : ℤ, h m = 0 := eq_zero_of_act_shift_eq (j := j) fun m n ↦ by
    have h := (hLN m n).2.2; rw [hb m] at h; linear_combination h
  have hjk_imp : j ≠ 0 → k 0 = 0 := fun hj ↦
    mul_eq_zero.mp hjk0 |>.resolve_left (Int.cast_ne_zero.mpr hj)
  have hs : ∀ m : ℤ, s m = k 0 := eq_const_of_yy_eq hjk_imp fun m n ↦ by
    have h := (hYY m n).2.2; rwa [he (m + n + 1)] at h
  refine ⟨k 0, hjk_imp, linearMap_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)⟩
  · rw [sw_homog_even_L hφ n, show (φ (swL K n)).modeL (n + j) = a n from rfl,
      show (φ (swL K n)).modeM (n + j) = b n from rfl,
      show (φ (swL K n)).modeN (n + j) = c n from rfl, ha n, hb n, hc n, zero_smul,
      add_zero, zero_smul, add_zero, LinearMap.smul_apply, LinearMap.id_apply]
    by_cases hj : j = 0 <;> simp [hj, hjk_imp]
  · rw [hM_simp n, he n, LinearMap.smul_apply, LinearMap.id_apply]
    by_cases hj : j = 0 <;> simp [hj, hjk_imp]
  · rw [sw_homog_even_N hφ n, show (φ (swN K n)).modeL (n + j) = g n from rfl,
      show (φ (swN K n)).modeM (n + j) = h n from rfl,
      show (φ (swN K n)).modeN (n + j) = k n from rfl, hg n, hh n, hk n, zero_smul,
      zero_add, zero_smul, zero_add, LinearMap.smul_apply, LinearMap.id_apply]
    by_cases hj : j = 0 <;> simp [hj, hjk_imp]
  · rw [sw_homog_even_Y hφ n, show (φ (swY K n)).modeY (n + j) = s n from rfl, hs n,
      LinearMap.smul_apply, LinearMap.id_apply]
    by_cases hj : j = 0 <;> simp [hj, hjk_imp]

/-- Every homogeneous `(2 : K)⁻¹`-derivation of `ExtendedSW K` of nonzero even degree `2 * j`
vanishes (`main.tex:426-429`). -/
theorem extendedSW_homog_even_eq_zero {j : ℤ} (hj : j ≠ 0)
    {φ : ExtendedSW K →ₗ[K] ExtendedSW K}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (swGrading K) ((2 : K)⁻¹) (2 * j) φ) :
    φ = 0 := by
  obtain ⟨c₀, hc0, hφ_eq⟩ := extendedSW_homog_even_aux hφ
  rw [hφ_eq, hc0 hj, zero_smul]

/-- Every degree-`0` homogeneous `(2 : K)⁻¹`-derivation of `ExtendedSW K` is a scalar multiple of
`LinearMap.id` (`main.tex:426-429`). -/
theorem extendedSW_homog_zero_eq_smul_id {φ : ExtendedSW K →ₗ[K] ExtendedSW K}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (swGrading K) ((2 : K)⁻¹) 0 φ) :
    ∃ c₀ : K, φ = c₀ • LinearMap.id := by
  obtain ⟨c₀, _, hφ_eq⟩ := extendedSW_homog_even_aux (j := 0) hφ
  exact ⟨c₀, hφ_eq⟩

/-- Every homogeneous `(2 : K)⁻¹`-derivation of `ExtendedSW K` of odd degree `2 * j + 1` vanishes
(`main.tex:473-512`). -/
theorem extendedSW_homog_odd_eq_zero {j : ℤ} {φ : ExtendedSW K →ₗ[K] ExtendedSW K}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (swGrading K) ((2 : K)⁻¹) (2 * j + 1) φ) :
    φ = 0 := by
  let α : ℤ → K := fun m ↦ (φ (swL K m)).modeY (m + j)
  let γ : ℤ → K := fun m ↦ (φ (swM K m)).modeY (m + j)
  let β : ℤ → K := fun m ↦ (φ (swN K m)).modeY (m + j)
  let σ : ℤ → K := fun m ↦ (φ (swY K m)).modeL (m + j + 1)
  let τ : ℤ → K := fun m ↦ (φ (swY K m)).modeM (m + j + 1)
  let μ : ℤ → K := fun m ↦ (φ (swY K m)).modeN (m + j + 1)
  have hL_eq : ∀ m : ℤ, φ (swL K m) = α m • swY K (m + j) := fun m ↦ eq_of_mem_swGrading_odd <| by
    rw [show 2 * (m + j) + 1 = (2 * j + 1) + 2 * m by omega]; exact hφ.map_mem (swL_mem_swGrading m)
  have hM_eq : ∀ m : ℤ, φ (swM K m) = γ m • swY K (m + j) := fun m ↦ eq_of_mem_swGrading_odd <| by
    rw [show 2 * (m + j) + 1 = (2 * j + 1) + 2 * m by omega]; exact hφ.map_mem (swM_mem_swGrading m)
  have hN_eq : ∀ m : ℤ, φ (swN K m) = β m • swY K (m + j) := fun m ↦ eq_of_mem_swGrading_odd <| by
    rw [show 2 * (m + j) + 1 = (2 * j + 1) + 2 * m by omega]; exact hφ.map_mem (swN_mem_swGrading m)
  have hY_eq : ∀ m : ℤ, φ (swY K m) = σ m • swL K (m + j + 1) + τ m • swM K (m + j + 1) +
      μ m • swN K (m + j + 1) := fun m ↦ eq_of_mem_swGrading_even <| by
    rw [show 2 * (m + j + 1) = (2 * j + 1) + (2 * m + 1) by omega]
    exact hφ.map_mem (swY_mem_swGrading m)
  have hcomm0 : ∀ n : ℤ, n ≠ -1 - j → ∀ y : ExtendedSW K,
      φ ⁅y, swY K n⁆ - ⁅φ y, swY K n⁆ = 0 := fun n hn y ↦ by
    have hψ := isHomogeneousDeltaDerivation_commutator_ad (swGrading K) (swY_mem_swGrading n) hφ
    rw [show (2 * j + 1) + (2 * n + 1) = 2 * (j + n + 1) by omega] at hψ
    have hy := DFunLike.congr_fun (extendedSW_homog_even_eq_zero (by omega) hψ) y
    rwa [commutator_ad_apply] at hy
  have cast_sub_ne : ∀ a b : ℤ, a ≠ b → ((a : K) - b) ≠ 0 := fun a b hab hc ↦
    hab (Int.cast_injective (sub_eq_zero.mp hc))
  have hγ : ∀ m : ℤ, γ m = 0 := fun m ↦ by
    let n : ℤ := max (m + j) (-1 - j) + 1
    have hval := hcomm0 n (by omega) (swM K m)
    rw [lie_swM_swY, map_zero, zero_sub, hM_eq m, smul_lie, lie_swY_swY, smul_smul,
      neg_eq_zero] at hval
    have hM : γ m * (((m : K) + j) - n) = 0 := by
      simpa [γ, neg_eq_zero, smul_smul] using
        congrArg (fun v : ExtendedSW K ↦ v.modeM (m + j + n + 1)) hval
    exact mul_eq_zero.mp hM |>.resolve_right (by simpa using cast_sub_ne (m + j) n (by omega))
  have hN_rel : ∀ m n : ℤ, n ≠ -1 - j →
      σ (m + n) = 0 ∧ μ (m + n) = 0 ∧ τ (m + n) = ((m : K) + j - n) * β m := fun m n hn ↦ by
    have hval := hcomm0 n hn (swN K m)
    rw [lie_swN_swY, hY_eq (m + n), hN_eq m, smul_lie, lie_swY_swY, smul_smul,
      show m + n + j + 1 = m + j + n + 1 by omega] at hval
    have hL := congrArg (fun v : ExtendedSW K ↦ v.modeL (m + j + n + 1)) hval
    have hN := congrArg (fun v : ExtendedSW K ↦ v.modeN (m + j + n + 1)) hval
    have hM := congrArg (fun v : ExtendedSW K ↦ v.modeM (m + j + n + 1)) hval
    refine ⟨by simpa using hL, by simpa using hN, ?_⟩
    have hM' : τ (m + n) - β m * ((m : K) + j - n) = 0 := by
      dsimp only [τ, β]; simpa using hM
    linear_combination hM'
  have hβ10 : β 1 = β 0 := by
    have ha1 := (hN_rel 1 (-j) (by omega)).2.2
    have hb1 := (hN_rel 0 (1 - j) (by omega)).2.2
    have ha2 := (hN_rel 1 (1 - j) (by omega)).2.2
    have hb2 := (hN_rel 0 (2 - j) (by omega)).2.2
    rw [zero_add] at hb1 hb2
    rw [show (1 : ℤ) + -j = 1 - j by omega] at ha1
    rw [show (1 : ℤ) + (1 - j) = 2 - j by omega] at ha2
    push_cast at ha1 hb1 ha2 hb2; linear_combination -(ha1 - hb1) + (ha2 - hb2)
  have hβ0 : β 0 = 0 := by
    have ha1 := (hN_rel 1 (-j) (by omega)).2.2
    have hb1 := (hN_rel 0 (1 - j) (by omega)).2.2
    rw [zero_add] at hb1; rw [show (1 : ℤ) + -j = 1 - j by omega, hβ10] at ha1
    have h2 : (2 : K) * β 0 = 0 := by push_cast at ha1 hb1; linear_combination hb1 - ha1
    exact mul_eq_zero.mp h2 |>.resolve_left two_ne_zero
  have hβ1 : β 1 = 0 := hβ10.trans hβ0
  have hσ : ∀ k : ℤ, σ k = 0 := fun k ↦ by
    by_cases hk : k = -1 - j
    · subst hk; simpa [show (1 : ℤ) + (-2 - j) = -1 - j by omega] using
        (hN_rel 1 (-2 - j) (by omega)).1
    · simpa using (hN_rel 0 k hk).1
  have hμ : ∀ k : ℤ, μ k = 0 := fun k ↦ by
    by_cases hk : k = -1 - j
    · subst hk; simpa [show (1 : ℤ) + (-2 - j) = -1 - j by omega] using
        (hN_rel 1 (-2 - j) (by omega)).2.1
    · simpa using (hN_rel 0 k hk).2.1
  have hτ : ∀ k : ℤ, τ k = 0 := fun k ↦ by
    by_cases hk : k = -1 - j
    · subst hk; have h := (hN_rel 1 (-2 - j) (by omega)).2.2
      rw [show (1 : ℤ) + (-2 - j) = -1 - j by omega, hβ1, mul_zero] at h; exact h
    · have h := (hN_rel 0 k hk).2.2; rw [zero_add, hβ0, mul_zero] at h; exact h
  have hY0 : ∀ k : ℤ, φ (swY K k) = 0 := fun k ↦ by
    rw [hY_eq k, hσ k, hτ k, hμ k, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
  have hβ : ∀ m : ℤ, β m = 0 := fun m ↦ by
    let n : ℤ := max (m + j) (-1 - j) + 1
    have h := (hN_rel m n (by omega)).2.2; rw [hτ (m + n)] at h
    exact mul_eq_zero.mp h.symm |>.resolve_left (by simpa using cast_sub_ne (m + j) n (by omega))
  have hα : ∀ m : ℤ, α m = 0 := fun m ↦ by
    let n : ℤ := max (m + j) (-1 - j) + 1
    have hval := hcomm0 n (by omega) (swL K m)
    rw [lie_swL_swY, map_smul, hY0 (m + n), smul_zero, zero_sub, hL_eq m,
      smul_lie, lie_swY_swY, smul_smul, neg_eq_zero] at hval
    have hM : α m * (((m : K) + j) - n) = 0 := by
      simpa [α, neg_eq_zero, smul_smul] using
        congrArg (fun v : ExtendedSW K ↦ v.modeM (m + j + n + 1)) hval
    exact mul_eq_zero.mp hM |>.resolve_right (by simpa using cast_sub_ne (m + j) n (by omega))
  refine linearMap_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [hL_eq n, hα n, zero_smul, LinearMap.zero_apply]
  · rw [hM_eq n, hγ n, zero_smul, LinearMap.zero_apply]
  · rw [hN_eq n, hβ n, zero_smul, LinearMap.zero_apply]
  · rw [hY0 n, LinearMap.zero_apply]

/-- Every `(2 : K)⁻¹`-derivation of `ExtendedSW K` is a scalar multiple of `LinearMap.id`
(`main.tex:402-404`). -/
theorem extendedSW_forall_isDeltaDerivation_inv_two {φ : ExtendedSW K →ₗ[K] ExtendedSW K}
    (hφ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ) :
    ∃ c₀ : K, φ = c₀ • LinearMap.id := by
  classical
  refine exists_eq_smul_id_of_gradeProj (swGrading K) ?_ (fun g hg ψ hψ ↦ ?_)
    (fun _ hψ ↦ extendedSW_homog_zero_eq_smul_id hψ) hφ
  · refine ⟨{swL K (-2), swL K (-1), swL K 1, swL K 2, swN K 1, swM K 1, swY K 0}, ?_⟩
    simpa only [Finset.coe_insert, Finset.coe_singleton] using lieSpan_sw_eq_top
  · rcases Int.even_or_odd' g with ⟨j, rfl | rfl⟩
    · exact extendedSW_homog_even_eq_zero (fun hj ↦ hg (by subst hj; rfl)) hψ
    · exact extendedSW_homog_odd_eq_zero hψ

/-- `ExtendedSW K` admits no nontrivial transposed Poisson algebra structure (`main.tex:402-404`).
-/
theorem extendedSW_not_isTransposedPoissonAlgebra
    (mul : ExtendedSW K →ₗ[K] ExtendedSW K →ₗ[K] ExtendedSW K) :
    ¬ LieAlgebra.IsTransposedPoissonAlgebra mul :=
  not_isTransposedPoissonAlgebra_of_forall_inv_two two_ne_zero
    (fun _ h ↦ extendedSW_forall_isDeltaDerivation_inv_two h) mul

end ExtendedSWRigidity

/-! ### 2. Twisted Heisenberg-Virasoro Rigidity (`TwistedHV K`, Theorem `tr`, `main.tex:539-541`) -/

section TwistedHVRigidity

open TwistedHV

variable {K : Type*} [Field K] [CharZero K]

private lemma ite_hv_modeL (p : Prop) [Decidable p] (z : TwistedHV K) (k : ℤ) :
    (if p then z else 0).1.modeL k = if p then z.1.modeL k else 0 := by split_ifs <;> simp

private lemma ite_hv_modeN (p : Prop) [Decidable p] (z : TwistedHV K) (k : ℤ) :
    (if p then z else 0).1.modeN k = if p then z.1.modeN k else 0 := by split_ifs <;> simp

private lemma eq_of_mem_hvGrading {k : ℤ} {x : TwistedHV K} (hx : x ∈ hvGrading K k) :
    x = x.1.modeL k • hvL K k + x.1.modeN k • hvN K k + x.1.centralL • hvCL K +
      x.1.centralLN • hvCLN K + x.1.centralN • hvCN K := by
  obtain ⟨hLN, _⟩ := mem_hvGrading_iff.mp hx
  have hhv := ExtendedSV.mem_hvSubalgebra_iff.mp x.2
  refine Subtype.ext <| ExtendedSV.ext (Finsupp.ext fun m ↦ ?_) (by simp [hhv.1])
    (Finsupp.ext fun m ↦ ?_) (by simp [hhv.2]) (by simp) (by simp) (by simp)
  · by_cases hm : m = k <;> simp [hm, Finsupp.single_eq_of_ne, fun h ↦ (hLN m h).1]
  · by_cases hm : m = k <;> simp [hm, Finsupp.single_eq_of_ne, fun h ↦ (hLN m h).2]

private lemma hv_homog_L {j : ℤ} {φ : TwistedHV K →ₗ[K] TwistedHV K}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (hvGrading K) ((2 : K)⁻¹) j φ) (n : ℤ) :
    φ (hvL K n) = (φ (hvL K n)).1.modeL (n + j) • hvL K (n + j) +
      (φ (hvL K n)).1.modeN (n + j) • hvN K (n + j) +
      (φ (hvL K n)).1.centralL • hvCL K + (φ (hvL K n)).1.centralLN • hvCLN K +
      (φ (hvL K n)).1.centralN • hvCN K :=
  eq_of_mem_hvGrading <| by rw [add_comm n j]; exact hφ.map_mem (hvL_mem_hvGrading n)

private lemma hv_homog_N {j : ℤ} {φ : TwistedHV K →ₗ[K] TwistedHV K}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (hvGrading K) ((2 : K)⁻¹) j φ) (n : ℤ) :
    φ (hvN K n) = (φ (hvN K n)).1.modeL (n + j) • hvL K (n + j) +
      (φ (hvN K n)).1.modeN (n + j) • hvN K (n + j) +
      (φ (hvN K n)).1.centralL • hvCL K + (φ (hvN K n)).1.centralLN • hvCLN K +
      (φ (hvN K n)).1.centralN • hvCN K :=
  eq_of_mem_hvGrading <| by rw [add_comm n j]; exact hφ.map_mem (hvN_mem_hvGrading n)

private lemma hv_mem_center_of_mode_eq_zero {x : TwistedHV K}
    (hL : x.1.modeL = 0) (hN : x.1.modeN = 0) :
    x ∈ LieAlgebra.center K (TwistedHV K) := by
  rw [LieModule.mem_maxTrivSubmodule]; intro y
  conv_lhs => rw [eq_sum_generators x]
  rw [hL, hN]
  simp [Finsupp.sum_zero_index]

private lemma hv_homog_aux {j : ℤ} {φ : TwistedHV K →ₗ[K] TwistedHV K}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (hvGrading K) ((2 : K)⁻¹) j φ) :
    ∃ a₀ : K, (j ≠ 0 → a₀ = 0) ∧ φ = a₀ • LinearMap.id := by
  let a : ℤ → K := fun n ↦ (φ (hvL K n)).1.modeL (n + j)
  let b : ℤ → K := fun n ↦ (φ (hvL K n)).1.modeN (n + j)
  let c : ℤ → K := fun n ↦ (φ (hvN K n)).1.modeL (n + j)
  let d : ℤ → K := fun n ↦ (φ (hvN K n)).1.modeN (n + j)
  have hNN_modeN : ∀ m n : ℤ, m + n ≠ 0 → (n : K) * c m - m * c n = 0 := fun m n hmn ↦ by
    have hbr := two_smul_half_deriv hφ.1 (hvN K m) (hvN K n)
    rw [lie_hvN_hvN, ite_eq_right_iff.mpr (fun h ↦ absurd h hmn), zero_smul, map_zero,
      smul_zero, hv_homog_N hφ m, hv_homog_N hφ n] at hbr
    have hN0 : 0 = c m * (n : K) + -(c n * (m : K)) := by
      simpa [c, smul_smul, ite_hv_modeN, show m + j + n = m + n + j by omega,
        show m + (n + j) = m + n + j by omega] using
        congrArg (fun v : TwistedHV K ↦ v.1.modeN (m + n + j)) hbr
    linear_combination -hN0
  have hc_lin : ∀ m : ℤ, c m = (m : K) * c 1 := fun m ↦ by
    by_cases hm : m = -1
    · subst hm
      have h2 := hNN_modeN 2 1 (by omega); have h12 := hNN_modeN (-1) 2 (by omega)
      have hsub : (2 : K) * (c (-1) - (-1 : ℤ) * c 1) = 0 := by
        push_cast at h2 h12 ⊢; linear_combination h12 - h2
      exact sub_eq_zero.mp (mul_eq_zero.mp hsub |>.resolve_left two_ne_zero)
    · have h := hNN_modeN m 1 (by omega); push_cast at h ⊢; linear_combination h
  have hLN_eq : ∀ m n : ℤ, m + n ≠ 0 →
      2 * (n : K) * c (m + n) = ((n : K) + j - m) * c n := fun m n hmn ↦ by
    have hbr := two_smul_half_deriv hφ.1 (hvL K m) (hvN K n)
    rw [lie_hvL_hvN, ite_eq_right_iff.mpr (fun h ↦ absurd h hmn), zero_smul, add_zero,
      map_smul, hv_homog_L hφ m, hv_homog_N hφ n, hv_homog_N hφ (m + n)] at hbr
    have hL0 : 2 * ((n : K) * c (m + n)) = c n * (((n : K) + j) - m) := by
      simpa [c, smul_smul, ite_hv_modeL, show m + j + n = m + n + j by omega,
        show m + (n + j) = m + n + j by omega] using
        congrArg (fun v : TwistedHV K ↦ v.1.modeL (m + n + j)) hbr
    linear_combination hL0
  have hc1 : c 1 = 0 := by
    have h1 := hLN_eq 2 1 (by omega); have h2 := hLN_eq 3 1 (by omega)
    rw [show (2 : ℤ) + 1 = 3 by omega, hc_lin 3] at h1
    rw [show (3 : ℤ) + 1 = 4 by omega, hc_lin 4] at h2
    have h3 : (3 : K) * c 1 = 0 := by push_cast at h1 h2; linear_combination h2 - h1
    exact mul_eq_zero.mp h3 |>.resolve_left (by norm_num)
  have hc : ∀ m : ℤ, c m = 0 := fun m ↦ by rw [hc_lin m, hc1, mul_zero]
  have hLL_modeL : ∀ m n : ℤ, m + n ≠ 0 →
      2 * ((n : K) - m) * a (m + n) =
        ((n : K) - (m + j)) * a m + ((n : K) + j - m) * a n := fun m n hmn ↦ by
    have hbr := two_smul_half_deriv hφ.1 (hvL K m) (hvL K n)
    rw [lie_hvL_hvL, ite_eq_right_iff.mpr (fun h ↦ absurd h hmn), zero_smul, add_zero,
      map_smul, hv_homog_L hφ m, hv_homog_L hφ n, hv_homog_L hφ (m + n)] at hbr
    have hL0 : 2 * (((n : K) - m) * a (m + n)) =
        a m * ((n : K) - (m + j)) + a n * (((n : K) + j) - m) := by
      simpa [a, smul_smul, ite_hv_modeL, show m + j + n = m + n + j by omega,
        show m + (n + j) = m + n + j by omega, show n + (m + j) = m + n + j by omega] using
        congrArg (fun v : TwistedHV K ↦ v.1.modeL (m + n + j)) hbr
    linear_combination hL0
  have ha_const : ∀ n : ℤ, a n = a 0 := by
    have ha_ne : ∀ n : ℤ, n ≠ 0 → n ≠ j → a n = a 0 := fun n hn0 hnj ↦ by
      have h := hLL_modeL 0 n (by omega); rw [zero_add] at h
      have hmul : ((n : K) - j) * (a n - a 0) = 0 := by push_cast at h; linear_combination h
      exact sub_eq_zero.mp (mul_eq_zero.mp hmul |>.resolve_left
        (sub_ne_zero.mpr fun hc ↦ hnj (Int.cast_injective hc)))
    intro n
    by_cases hn0 : n = 0
    · rw [hn0]
    · by_cases hnj : n = j
      · rw [hnj]
        have h := hLL_modeL (-j) (2 * j) (by omega)
        have hjn0 : j ≠ 0 := fun hj0 ↦ hn0 (hnj.trans hj0)
        rw [ha_ne (-j) (by omega) (by omega), ha_ne (2 * j) (by omega) (by omega),
          show -j + 2 * j = j by omega] at h
        have h6 : (6 * (j : K)) * (a j - a 0) = 0 := by push_cast at h; linear_combination h
        exact sub_eq_zero.mp (mul_eq_zero.mp h6 |>.resolve_left
          (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hjn0)))
      · exact ha_ne n hn0 hnj
  have hj_a0 : j ≠ 0 → a 0 = 0 := fun hj ↦ by
    have hcent : ∀ m : ℤ,
        2 * (((-m - j : ℤ) : K) - m) * (φ (hvL K (-j))).1.centralL =
          a 0 * algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff (m + j)) +
          a 0 * algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) := fun m ↦ by
      have hbr := two_smul_half_deriv hφ.1 (hvL K m) (hvL K (-m - j))
      rw [lie_hvL_hvL, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_smul,
        add_zero, show m + (-m - j) = -j by omega, map_smul, hv_homog_L hφ m,
        hv_homog_L hφ (-m - j), hv_homog_L hφ (-j)] at hbr
      have hC : 2 * ((((-m - j : ℤ) : K) - m) * (φ (hvL K (-j))).1.centralL) =
          a m * algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff (m + j)) +
            a (-m - j) * algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) := by
        simpa [a, smul_smul, show m + j + (-m - j) = 0 by omega,
          show m + ((-m - j) + j) = 0 by omega] using
          congrArg (fun v : TwistedHV K ↦ v.1.centralL) hbr
      rw [ha_const m, ha_const (-m - j)] at hC
      push_cast at hC ⊢; linear_combination hC
    have hq : (LieAlgebra.Virasoro.centralCoeff (3 + j) + LieAlgebra.Virasoro.centralCoeff 3) -
        3 * (LieAlgebra.Virasoro.centralCoeff (2 + j) + LieAlgebra.Virasoro.centralCoeff 2) +
        3 * (LieAlgebra.Virasoro.centralCoeff (1 + j) + LieAlgebra.Virasoro.centralCoeff 1) -
        (LieAlgebra.Virasoro.centralCoeff (0 + j) + LieAlgebra.Virasoro.centralCoeff 0) = 1 := by
      simp only [LieAlgebra.Virasoro.centralCoeff_def]; push_cast; ring
    have hqK := congrArg (algebraMap ℚ K) hq
    simp only [map_sub, map_add, map_mul, map_ofNat, map_one] at hqK
    have hc0 := hcent 0; have hc1 := hcent 1; have hc2 := hcent 2; have hc3 := hcent 3
    push_cast at hc0 hc1 hc2 hc3
    linear_combination -(hc3 - 3 * hc2 + 3 * hc1 - hc0) - a 0 * hqK
  have hb : ∀ m : ℤ, b m = 0 := eq_zero_of_vir_shift_eq (j := j) fun m n hcond ↦ by
    have hbr := two_smul_half_deriv hφ.1 (hvL K m) (hvL K n)
    have hcc0 : (if m + n = 0 then
        algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0) = 0 := by
      rcases hcond with hmn | rfl <;> [exact ite_eq_right_iff.mpr fun h ↦ absurd h hmn; simp]
    rw [lie_hvL_hvL, hcc0, zero_smul, add_zero, map_smul, hv_homog_L hφ m, hv_homog_L hφ n,
      hv_homog_L hφ (m + n)] at hbr
    have hN0 : 2 * (((n : K) - m) * b (m + n)) =
        b m * (-(j : K) + -(m : K)) + b n * ((n : K) + j) := by
      simpa [b, smul_smul, ite_hv_modeN, show m + j + n = m + n + j by omega,
        show m + (n + j) = m + n + j by omega, show n + (m + j) = m + n + j by omega] using
        congrArg (fun v : TwistedHV K ↦ v.1.modeN (m + n + j)) hbr
    linear_combination hN0
  have hLN_modeN : ∀ m n : ℤ, (m = 0 ∨ m = 1) →
      2 * (n : K) * d (m + n) = (n : K) * a m + ((n : K) + j) * d n := fun m n hm ↦ by
    have hbr := two_smul_half_deriv hφ.1 (hvL K m) (hvN K n)
    have hm0 : ((m ^ 2 - m : ℤ) : K) = 0 := by rcases hm with rfl | rfl <;> norm_num
    have hcc0 : (if m + n = 0 then ((m ^ 2 - m : ℤ) : K) else 0) = 0 := by
      split_ifs <;> simp [hm0]
    rw [lie_hvL_hvN, hcc0, zero_smul, add_zero, map_smul, hv_homog_L hφ m, hv_homog_N hφ n,
      hv_homog_N hφ (m + n)] at hbr
    have hN0 : 2 * ((n : K) * d (m + n)) =
        a m * (n : K) + d n * ((n : K) + j) := by
      simpa [a, d, smul_smul, ite_hv_modeN, show m + j + n = m + n + j by omega,
        show m + (n + j) = m + n + j by omega] using
        congrArg (fun v : TwistedHV K ↦ v.1.modeN (m + n + j)) hbr
    linear_combination hN0
  have hd : ∀ n : ℤ, d n = a 0 := by
    by_cases hj : j = 0
    · subst hj
      have hdnz : ∀ n : ℤ, n ≠ 0 → d n = a 0 := fun n hn ↦ by
        have h := hLN_modeN 0 n (Or.inl rfl); rw [zero_add] at h
        have hmul : (n : K) * (d n - a 0) = 0 := by linear_combination h
        exact sub_eq_zero.mp (mul_eq_zero.mp hmul |>.resolve_left (Int.cast_ne_zero.mpr hn))
      intro n
      by_cases hn : n = 0
      · subst hn
        have h := hLN_modeN 1 (-1) (Or.inr rfl)
        rw [ha_const 1, hdnz (-1) (by omega)] at h
        have h2 : (2 : K) * (d 0 - a 0) = 0 := by push_cast at h; linear_combination -h
        exact sub_eq_zero.mp (mul_eq_zero.mp h2 |>.resolve_left two_ne_zero)
      · exact hdnz n hn
    · have ha0 : a 0 = 0 := hj_a0 hj
      have hd_ne : ∀ n : ℤ, n ≠ j → d n = 0 := fun n hnj ↦ by
        have h := hLN_modeN 0 n (Or.inl rfl); rw [zero_add, ha0, mul_zero, zero_add] at h
        have hmul : ((n : K) - j) * d n = 0 := by linear_combination h
        exact mul_eq_zero.mp hmul |>.resolve_left
          (sub_ne_zero.mpr fun hc ↦ hnj (Int.cast_injective hc))
      intro n; rw [ha0]
      by_cases hnj : n = j
      · have hbr := two_smul_half_deriv hφ.1 (hvL K j) (hvN K j)
        rw [lie_hvL_hvN, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_smul,
          add_zero, map_smul, hv_homog_L hφ j, hv_homog_N hφ j, hv_homog_N hφ (j + j)] at hbr
        have hN : 2 * ((j : K) * d (j + j)) = a j * (j : K) + d j * ((j : K) + j) := by
          simpa [a, d, smul_smul, ite_hv_modeN, show j + (j + j) = j + j + j by omega] using
            congrArg (fun v : TwistedHV K ↦ v.1.modeN (j + j + j)) hbr
        rw [hd_ne (j + j) (by omega), ha_const j, ha0] at hN
        have h2 : (2 * (j : K)) * d j = 0 := by linear_combination -hN
        rw [hnj]
        exact mul_eq_zero.mp h2 |>.resolve_left (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hj))
      · exact hd_ne n hnj
  have hmem_center : ∀ x : TwistedHV K, φ x - a 0 • x ∈ LieAlgebra.center K (TwistedHV K) := by
    let C := LieAlgebra.center K (TwistedHV K)
    let q := C.toSubmodule.mkQ
    let ψ : TwistedHV K →ₗ[K] TwistedHV K := φ - a 0 • LinearMap.id
    suffices hq : q.comp ψ = 0 from fun x ↦ by
      change ψ x ∈ C.toSubmodule
      rw [← Submodule.ker_mkQ C.toSubmodule, LinearMap.mem_ker]; exact DFunLike.congr_fun hq x
    have hq_mem : ∀ z : TwistedHV K, z ∈ C → q (ψ z) = 0 := fun z hz ↦ by
      change q (φ z - a 0 • z) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact C.sub_mem (mem_center_of_mem_inv_two two_ne_zero hφ.1 hz) (C.smul_mem _ hz)
    refine linearMap_ext (fun n ↦ ?_) (fun n ↦ ?_)
      (hq_mem (hvCL K) (hv_mem_center_of_mode_eq_zero (by simp) (by simp)))
      (hq_mem (hvCLN K) (hv_mem_center_of_mode_eq_zero (by simp) (by simp)))
      (hq_mem (hvCN K) (hv_mem_center_of_mode_eq_zero (by simp) (by simp)))
    · change q (φ (hvL K n) - a 0 • hvL K n) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine hv_mem_center_of_mode_eq_zero ?_ ?_
      · rw [hv_homog_L hφ n, show (φ (hvL K n)).1.modeL (n + j) = a n from rfl, ha_const n,
          show (φ (hvL K n)).1.modeN (n + j) = b n from rfl, hb n, zero_smul, add_zero]
        ext m; by_cases hj : j = 0 <;> simp [hj, hj_a0]
      · rw [hv_homog_L hφ n, show (φ (hvL K n)).1.modeN (n + j) = b n from rfl, hb n, zero_smul]
        ext m; simp
    · change q (φ (hvN K n) - a 0 • hvN K n) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine hv_mem_center_of_mode_eq_zero ?_ ?_
      · rw [hv_homog_N hφ n, show (φ (hvN K n)).1.modeL (n + j) = c n from rfl, hc n, zero_smul]
        ext m; simp
      · rw [hv_homog_N hφ n, show (φ (hvN K n)).1.modeL (n + j) = c n from rfl, hc n,
          zero_smul, zero_add, show (φ (hvN K n)).1.modeN (n + j) = d n from rfl, hd n]
        ext m; by_cases hj : j = 0 <;> simp [hj, hj_a0]
  exact ⟨a 0, hj_a0, eq_smul_id_of_sub_mem_center_of_derived_eq_top two_ne_zero
    derivedSeries_one_hv_eq_top hφ.1 hmem_center⟩

/-- Every homogeneous `(2 : K)⁻¹`-derivation of `TwistedHV K` of nonzero degree `j ≠ 0` vanishes.
-/
theorem twistedHV_homog_ne_zero {j : ℤ} (hj : j ≠ 0) {φ : TwistedHV K →ₗ[K] TwistedHV K}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (hvGrading K) ((2 : K)⁻¹) j φ) :
    φ = 0 := by
  obtain ⟨a₀, ha0, hφ_eq⟩ := hv_homog_aux hφ
  rw [hφ_eq, ha0 hj, zero_smul]

/-- Every degree-`0` homogeneous `(2 : K)⁻¹`-derivation of `TwistedHV K` is a scalar multiple of
`LinearMap.id`. -/
theorem twistedHV_homog_zero_eq_smul_id {φ : TwistedHV K →ₗ[K] TwistedHV K}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (hvGrading K) ((2 : K)⁻¹) 0 φ) :
    ∃ c₀ : K, φ = c₀ • LinearMap.id := by
  obtain ⟨a₀, _, hφ_eq⟩ := hv_homog_aux (j := 0) hφ
  exact ⟨a₀, hφ_eq⟩

/-- Every `(2 : K)⁻¹`-derivation of `TwistedHV K` is a scalar multiple of `LinearMap.id`
(`main.tex:539-541`, Theorem `tr`). -/
theorem twistedHV_forall_isDeltaDerivation_inv_two {φ : TwistedHV K →ₗ[K] TwistedHV K}
    (hφ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ) :
    ∃ c₀ : K, φ = c₀ • LinearMap.id := by
  classical
  refine exists_eq_smul_id_of_gradeProj (hvGrading K) ?_
    (fun _ hg _ hψ ↦ twistedHV_homog_ne_zero hg hψ)
    (fun _ hψ ↦ twistedHV_homog_zero_eq_smul_id hψ) hφ
  refine ⟨{hvL K (-2), hvL K (-1), hvL K 1, hvL K 2, hvN K 1}, ?_⟩
  simpa only [Finset.coe_insert, Finset.coe_singleton] using lieSpan_hv_eq_top

/-- `TwistedHV K` admits no nontrivial transposed Poisson algebra structure (`main.tex:539-541`).
-/
theorem twistedHV_not_isTransposedPoissonAlgebra
    (mul : TwistedHV K →ₗ[K] TwistedHV K →ₗ[K] TwistedHV K) :
    ¬ LieAlgebra.IsTransposedPoissonAlgebra mul :=
  not_isTransposedPoissonAlgebra_of_forall_inv_two two_ne_zero
    (fun _ h ↦ twistedHV_forall_isDeltaDerivation_inv_two h) mul

end TwistedHVRigidity

end Papers.arxiv_2408_14160
