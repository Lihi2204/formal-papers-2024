module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin M. Brown, Luke T. Peterson, Damennick
   B. Henry, Daniel J. Scheeres, "Structure of Periodic Orbit Families in the Hill Restricted
   4-Body Problem", arXiv:2402.19181, https://arxiv.org/abs/2402.19181, DOI:
   https://doi.org/10.1137/24m1637301. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19181.KeplerBenchmarks
public import Papers.arxiv_2402_19181.MelnikovHarmonics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Resonant Half-Period Melnikov Factorization, Vanishing Corollaries, and Benchmarks

This module proves the resonant sine-sum identities, Proposition 3 half-period
factorization `M = 2 A B` for both `h₂` and `h₃`, the integer-`π`, `a > 1`, and vertical-orbit
vanishing corollaries, and genuine non-constant periodic CR3BP and interior-mass (`μ ∈ (0, 1)`)
benchmarks with non-zero Melnikov integrals (`arXiv:2402.19181`, Sections 3.2, 4, Appendix B.2).

## Main declarations

- **Resonant sums and Proposition 3 factorization**: `hr4bpMelnikovFactorA`,
  `hr4bpMelnikovHalfIntegralB2`, `hr4bpMelnikovHalfIntegralB3`, `sum_sin_two_add_mul_eq_csc`,
  `sum_sin_two_add_mul_eq_factorA`,
  `melnikovIntegral_hr4bpPerturbH2_eq_two_mul_of_isHalfPeriodSymmetric_hasDerivAt`,
  `melnikovIntegral_hr4bpPerturbH3_eq_two_mul_of_isHalfPeriodSymmetric_hasDerivAt`,
  `melnikovIntegral_hr4bpPerturbH2_eq_two_mul_of_isHalfPeriodSymmetric`,
  `melnikovIntegral_hr4bpPerturbH3_eq_two_mul_of_isHalfPeriodSymmetric`.
- **Vanishing corollaries**: `melnikovIntegral_hr4bpPerturbH2_eq_zero_of_nat_mul_pi`,
  `melnikovIntegral_hr4bpPerturbH3_eq_zero_of_nat_mul_pi`,
  `melnikovIntegral_hr4bpPerturbH2_eq_zero_of_one_lt_coprime`,
  `melnikovIntegral_hr4bpPerturbH3_eq_zero_of_one_lt_coprime`,
  `melnikovIntegral_hr4bpPerturbH2_eq_zero_of_pi_add_pi_div_four`,
  `melnikovIntegral_hr4bpPerturbH3_eq_zero_of_pi_add_pi_div_four`.
- **Intended-domain non-vacuity benchmarks**: `hr4bpMelnikovHalfIntegralB2_keplerEcc_eq`,
  `hr4bpMelnikovHalfIntegralB2_keplerEcc_pos`, `melnikovIntegral_hr4bpPerturbH2_keplerEcc_eq`,
  `exists_cr3bp_periodic_orbit_melnikov_ne_zero`, `exists_interior_mass_periodic_melnikovH3_pos`.

## Source correspondence

- `3_2_PHMF.tex`: Proposition 3 (`\label{pro:P3}`, lines 46-101).
- `A2_2_A2S2.tex`: `\label{eqn:trigid2}`, `\label{eqn:HP2ATI}`.
- `4_POMR.tex`: vertical-orbit crossing vanishing (line 31).

## Formalization Notes

`sum_sin_two_add_mul_eq_csc` guards the removable `csc(T*)` singularity at `a = 1, T* = b π` in
intermediate step `\label{eqn:HP2ATIA}` (`A2_2_A2S2.tex`, line 389), while
`sum_sin_two_add_mul_eq_factorA` and Proposition 3 hold unconditionally.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_19181

private lemma hasDerivAt_coord_of_hasDerivAt {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hγ : HasDerivAt γ w t) (i : Fin 3) :
    HasDerivAt (fun u ↦ γ u i) (w i) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := γ t)).comp_hasDerivAt t hγ

private lemma periodic_vel_of_deriv {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar : ℝ}
    (hDeriv : ∀ t, HasDerivAt r (v t) t) (hr : Function.Periodic r TStar) :
    Function.Periodic v TStar := fun t ↦ by
  have hshift : HasDerivAt (fun u ↦ r (u + TStar)) (v (t + TStar)) t := by
    have h := (hDeriv (t + TStar)).scomp t ((hasDerivAt_id' t).add_const TStar); rwa [one_smul] at h
  rw [show (fun u ↦ r (u + TStar)) = r from funext hr] at hshift; exact hshift.unique (hDeriv t)


/-! ### 3. Resonant Trigonometric Sums, Half-Period Factorization, and Vanishing Corollaries -/

/-- Epoch factor $A(a, \tau_0)$ in $M = 2 A B$, equal to $\sin(2\tau_0)$ if $a = 1$ else $0$. -/
def hr4bpMelnikovFactorA (a : ℕ) (τ₀ : ℝ) : ℝ := if a = 1 then Real.sin (2 * τ₀) else 0
lemma hr4bpMelnikovFactorA_def (a : ℕ) (τ₀ : ℝ) :
    hr4bpMelnikovFactorA a τ₀ = if a = 1 then Real.sin (2 * τ₀) else 0 := by rfl
@[simp] theorem hr4bpMelnikovFactorA_one (τ₀ : ℝ) :
    hr4bpMelnikovFactorA 1 τ₀ = Real.sin (2 * τ₀) := by simp [hr4bpMelnikovFactorA_def]
/-- When `a ≠ 1`, `hr4bpMelnikovFactorA a τ₀` vanishes. -/
theorem hr4bpMelnikovFactorA_of_ne_one {a : ℕ} (ha : a ≠ 1) (τ₀ : ℝ) :
    hr4bpMelnikovFactorA a τ₀ = 0 := by simp [hr4bpMelnikovFactorA_def, ha]

/-- Half-period integral factor $B_2$ for `hr4bpPerturbH2 μ` over `[0, TStar / 2]`. -/
def hr4bpMelnikovHalfIntegralB2 (μ : ℝ) (rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3))
    (TStar s : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..(TStar / 2),
    (hr4bpMelnikovK2 μ (rStar (s + τ), vStar (s + τ)) * Real.cos (2 * τ) -
      hr4bpMelnikovJ2 μ (rStar (s + τ), vStar (s + τ)) * Real.sin (2 * τ))
lemma hr4bpMelnikovHalfIntegralB2_def (μ : ℝ) (rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3))
    (TStar s : ℝ) : hr4bpMelnikovHalfIntegralB2 μ rStar vStar TStar s =
      ∫ τ in (0 : ℝ)..(TStar / 2),
        (hr4bpMelnikovK2 μ (rStar (s + τ), vStar (s + τ)) * Real.cos (2 * τ) -
          hr4bpMelnikovJ2 μ (rStar (s + τ), vStar (s + τ)) * Real.sin (2 * τ)) := by rfl

/-- Half-period integral factor $B_3$ for `hr4bpPerturbH3 μ` over `[0, TStar / 2]`. -/
def hr4bpMelnikovHalfIntegralB3 (μ : ℝ) (rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3))
    (TStar s : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..(TStar / 2),
    (hr4bpMelnikovK3 μ (rStar (s + τ), vStar (s + τ)) * Real.cos (2 * τ) -
      hr4bpMelnikovJ3 μ (rStar (s + τ), vStar (s + τ)) * Real.sin (2 * τ))
lemma hr4bpMelnikovHalfIntegralB3_def (μ : ℝ) (rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3))
    (TStar s : ℝ) : hr4bpMelnikovHalfIntegralB3 μ rStar vStar TStar s =
      ∫ τ in (0 : ℝ)..(TStar / 2),
        (hr4bpMelnikovK3 μ (rStar (s + τ), vStar (s + τ)) * Real.cos (2 * τ) -
          hr4bpMelnikovJ3 μ (rStar (s + τ), vStar (s + τ)) * Real.sin (2 * τ)) := by rfl

/-- Closed-form cosecant identity for $\sum_{k=0}^{a-1} \sin(2(\tau_0 + k T^*))$ when
$\sin(T^*) \ne 0$. -/
theorem sum_sin_two_add_mul_eq_csc {TStar : ℝ} (hSin : Real.sin TStar ≠ 0) (a : ℕ) (τ₀ : ℝ) :
    ∑ k ∈ Finset.range a, Real.sin (2 * (τ₀ + (k : ℝ) * TStar)) =
      (Real.sin TStar)⁻¹ * Real.sin ((a : ℝ) * TStar) *
        Real.sin (((a : ℝ) - 1) * TStar + 2 * τ₀) := by
  have hTrig : ∀ u v : ℝ, Real.cos (u - v) - Real.cos (u + v) = 2 * Real.sin u * Real.sin v :=
    fun u v ↦ by rw [Real.cos_sub, Real.cos_add]; ring
  have hTel : 2 * Real.sin TStar * ∑ k ∈ Finset.range a, Real.sin (2 * (τ₀ + (k : ℝ) * TStar)) =
      Real.cos (2 * τ₀ - TStar) - Real.cos (2 * τ₀ + (2 * (a : ℝ) - 1) * TStar) := by
    induction a with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
      rw [mul_zero, show 2 * τ₀ + (2 * (0 : ℝ) - 1) * TStar = 2 * τ₀ - TStar by ring, sub_self]
    | succ a ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hStep := hTrig (2 * (τ₀ + (a : ℝ) * TStar)) TStar
      rw [show 2 * (τ₀ + (a : ℝ) * TStar) - TStar = 2 * τ₀ + (2 * (a : ℝ) - 1) * TStar by ring,
        show 2 * (τ₀ + (a : ℝ) * TStar) + TStar =
          2 * τ₀ + (2 * ((a + 1 : ℕ) : ℝ) - 1) * TStar by push_cast; ring] at hStep; linarith
  have hRhs := hTrig (((a : ℝ) - 1) * TStar + 2 * τ₀) ((a : ℝ) * TStar)
  rw [show (((a : ℝ) - 1) * TStar + 2 * τ₀) - (a : ℝ) * TStar = 2 * τ₀ - TStar by ring,
    show (((a : ℝ) - 1) * TStar + 2 * τ₀) + (a : ℝ) * TStar =
      2 * τ₀ + (2 * (a : ℝ) - 1) * TStar by ring] at hRhs
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hSin) ?_; rw [hTel, hRhs]; field_simp [hSin]

/-- Resonant evaluation of $\sum_{k=0}^{a-1} \sin(2(\tau_0 + k T^*))$ to `hr4bpMelnikovFactorA a τ₀`
whenever `Nat.Coprime a b` and `a * TStar = b * π`. -/
theorem sum_sin_two_add_mul_eq_factorA {TStar : ℝ} {a b : ℕ}
    (hCoprime : Nat.Coprime a b) (hRes : (a : ℝ) * TStar = (b : ℝ) * Real.pi) (τ₀ : ℝ) :
    ∑ k ∈ Finset.range a, Real.sin (2 * (τ₀ + (k : ℝ) * TStar)) = hr4bpMelnikovFactorA a τ₀ := by
  by_cases ha1 : a = 1
  · subst ha1; simp
  · rw [hr4bpMelnikovFactorA_of_ne_one ha1]
    by_cases hSin : Real.sin TStar = 0
    · exfalso; obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hSin
      have hMul : ((a : ℤ) * n : ℝ) * Real.pi = ((b : ℤ) : ℝ) * Real.pi := by
        calc ((a : ℤ) * n : ℝ) * Real.pi = (a : ℝ) * ((n : ℝ) * Real.pi) := by push_cast; ring
          _ = ((b : ℤ) : ℝ) * Real.pi := by rw [hn]; push_cast; exact hRes
      have hIntEq : (a : ℤ) * n = (b : ℤ) := by
        exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hMul
      exact ha1 (hCoprime.eq_one_of_dvd (Int.ofNat_dvd.mp ⟨n, hIntEq.symm⟩))
    · rw [sum_sin_two_add_mul_eq_csc hSin a τ₀, hRes,
        show (b : ℝ) * Real.pi = ((b : ℤ) : ℝ) * Real.pi by push_cast; rfl,
        Real.sin_int_mul_pi, mul_zero, zero_mul]

private lemma nonneg_period_of_coprime_res {TStar : ℝ} {a b : ℕ}
    (hCoprime : Nat.Coprime a b) (hRes : (a : ℝ) * TStar = (b : ℝ) * Real.pi) : 0 ≤ TStar := by
  rcases Nat.eq_zero_or_pos a with rfl | haPos
  · have hb1 : b = 1 := by simpa using hCoprime
    subst hb1; exfalso; simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul] at hRes
    exact Real.pi_ne_zero hRes.symm
  · exact nonneg_of_mul_nonneg_right
      (hRes.symm ▸ mul_nonneg (Nat.cast_nonneg b) Real.pi_pos.le) (Nat.cast_pos.mpr haPos)

private lemma sum_paired_harmonics_eq_factorA {TStar : ℝ} {a b : ℕ}
    (hCoprime : Nat.Coprime a b) (hRes : (a : ℝ) * TStar = (b : ℝ) * Real.pi) (τ₀ τ : ℝ) :
    (∑ k ∈ Finset.range a, (Real.cos (2 * (τ₀ + (k : ℝ) * TStar + τ)) -
        Real.cos (2 * (τ₀ + ((k + 1 : ℕ) : ℝ) * TStar - τ))) =
      -2 * hr4bpMelnikovFactorA a τ₀ * Real.sin (2 * τ)) ∧
    (∑ k ∈ Finset.range a, (Real.sin (2 * (τ₀ + (k : ℝ) * TStar + τ)) +
        Real.sin (2 * (τ₀ + ((k + 1 : ℕ) : ℝ) * TStar - τ))) =
      2 * hr4bpMelnikovFactorA a τ₀ * Real.cos (2 * τ)) := by
  have hShift : ∀ (f : ℕ → ℝ), f a = f 0 → ∑ k ∈ Finset.range a, f (k + 1) =
      ∑ k ∈ Finset.range a, f k := fun f hEnd ↦ by
    have hSub : ∀ n, ∑ k ∈ Finset.range n, f (k + 1) - ∑ k ∈ Finset.range n, f k = f n - f 0 :=
      fun n ↦ by induction n with
        | zero => simp
        | succ m _ => rw [Finset.sum_range_succ, Finset.sum_range_succ _ m]; linarith
    linarith [hSub a, hEnd]
  have hArg : 2 * (τ₀ + (a : ℝ) * TStar - τ) = 2 * (τ₀ - τ) + ((b : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [show 2 * (τ₀ + (a : ℝ) * TStar - τ) = 2 * (τ₀ - τ) + 2 * ((a : ℝ) * TStar) by ring, hRes]
    push_cast; ring
  let fc : ℕ → ℝ := fun k ↦ Real.cos (2 * (τ₀ + (k : ℝ) * TStar - τ))
  let fs : ℕ → ℝ := fun k ↦ Real.sin (2 * (τ₀ + (k : ℝ) * TStar - τ))
  have hfcEnd : fc a = fc 0 := by
    simp only [fc, Nat.cast_zero, zero_mul, add_zero, hArg, Real.cos_add_int_mul_two_pi]
  have hfsEnd : fs a = fs 0 := by
    simp only [fs, Nat.cast_zero, zero_mul, add_zero, hArg, Real.sin_add_int_mul_two_pi]
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_sub_distrib, hShift fc hfcEnd, ← Finset.sum_sub_distrib,
      show (fun k : ℕ ↦ Real.cos (2 * (τ₀ + (k : ℝ) * TStar + τ)) - fc k) =
        fun k : ℕ ↦ (-2 * Real.sin (2 * τ)) * Real.sin (2 * (τ₀ + (k : ℝ) * TStar)) from
      funext fun k ↦ by
        dsimp only [fc]; rw [show 2 * (τ₀ + (k : ℝ) * TStar + τ) =
          2 * (τ₀ + (k : ℝ) * TStar) + 2 * τ by ring, show 2 * (τ₀ + (k : ℝ) * TStar - τ) =
          2 * (τ₀ + (k : ℝ) * TStar) - 2 * τ by ring, Real.cos_add, Real.cos_sub]; ring,
      ← Finset.mul_sum, sum_sin_two_add_mul_eq_factorA hCoprime hRes τ₀]; ring
  · rw [Finset.sum_add_distrib, hShift fs hfsEnd, ← Finset.sum_add_distrib,
      show (fun k : ℕ ↦ Real.sin (2 * (τ₀ + (k : ℝ) * TStar + τ)) + fs k) =
        fun k : ℕ ↦ (2 * Real.cos (2 * τ)) * Real.sin (2 * (τ₀ + (k : ℝ) * TStar)) from
      funext fun k ↦ by
        dsimp only [fs]; rw [show 2 * (τ₀ + (k : ℝ) * TStar + τ) =
          2 * (τ₀ + (k : ℝ) * TStar) + 2 * τ by ring, show 2 * (τ₀ + (k : ℝ) * TStar - τ) =
          2 * (τ₀ + (k : ℝ) * TStar) - 2 * τ by ring, Real.sin_add, Real.sin_sub]; ring,
      ← Finset.mul_sum, sum_sin_two_add_mul_eq_factorA hCoprime hRes τ₀]; ring

private lemma continuous_hr4bpMelnikovJK_along {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hr : Continuous r) (hv : Continuous v) (h1 : ∀ t, cr3bpPrimaryVec1 μ (r t) ≠ 0)
    (h2 : ∀ t, cr3bpPrimaryVec2 μ (r t) ≠ 0) :
    Continuous (fun t ↦ hr4bpMatrixEntryA μ (r t)) ∧
      Continuous (fun t ↦ hr4bpMelnikovJ2 μ (r t, v t)) ∧
      Continuous (fun t ↦ hr4bpMelnikovK2 μ (r t, v t)) ∧
      Continuous (fun t ↦ hr4bpMelnikovJ3 μ (r t, v t)) ∧
      Continuous (fun t ↦ hr4bpMelnikovK3 μ (r t, v t)) := by
  have hc1 : Continuous (fun t ↦ cr3bpPrimaryVec1 μ (r t)) := by
    simp_rw [cr3bpPrimaryVec1_def]; exact hr.add continuous_const
  have hc2 : Continuous (fun t ↦ cr3bpPrimaryVec2 μ (r t)) := by
    simp_rw [cr3bpPrimaryVec2_def]; exact hr.sub continuous_const
  have hn1 (k : ℕ) (t : ℝ) := pow_ne_zero k (norm_ne_zero_iff.mpr (h1 t))
  have hn2 (k : ℕ) (t : ℝ) := pow_ne_zero k (norm_ne_zero_iff.mpr (h2 t))
  have hkap (k : ℕ) : Continuous (fun t ↦ hr4bpKappa μ k (r t)) := by
    simp_rw [hr4bpKappa_def]; exact (continuous_const.div (hc1.norm.pow k) (hn1 k)).sub
      (continuous_const.div (hc2.norm.pow k) (hn2 k))
  have hr_i (i : Fin 3) : Continuous (fun t : ℝ ↦ (r t i : ℝ)) :=
    (PiLp.continuous_apply 2 _ i).comp hr
  have hv_i (i : Fin 3) : Continuous (fun t : ℝ ↦ (v t i : ℝ)) :=
    (PiLp.continuous_apply 2 _ i).comp hv
  have h3 := hkap 3; have h5 := hkap 5; have hx := hr_i 0; have hy := hr_i 1; have hz := hr_i 2
  have hvx := hv_i 0; have hvy := hv_i 1; have hvz := hv_i 2
  have hA : Continuous (fun t ↦ hr4bpMatrixEntryA μ (r t)) := by
    simp_rw [hr4bpMatrixEntryA_def]
    exact (by fun_prop : Continuous fun t ↦ hr4bpKappa μ 3 (r t) -
      3 * (r t 0 + μ) ^ 2 * hr4bpKappa μ 5 (r t)).sub (continuous_const.mul
      ((by fun_prop : Continuous fun t ↦ 2 * (r t 0 + μ) - 1).div (hc2.norm.pow 5) (hn2 5)))
  have hB : Continuous (fun t ↦ hr4bpMatrixEntryB μ (r t)) := by
    simp_rw [hr4bpMatrixEntryB_def]; fun_prop
  have hD : Continuous (fun t ↦ hr4bpMatrixEntryD μ (r t)) := by
    simp_rw [hr4bpMatrixEntryD_def]; exact continuous_const.mul h5
  have hE : Continuous (fun t ↦ hr4bpMatrixEntryE μ (r t)) := by
    simp_rw [hr4bpMatrixEntryE_def]; exact continuous_const.div (hc2.norm.pow 5) (hn2 5)
  exact ⟨hA, by simp_rw [hr4bpMelnikovJ2_def]; fun_prop,
    by simp_rw [hr4bpMelnikovK2_def]; fun_prop, by simp_rw [hr4bpMelnikovJ3_def]; fun_prop,
    by simp_rw [hr4bpMelnikovK3_def]; fun_prop⟩

private lemma melnikovIntegral_eq_two_mul_factorA_unified
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {J K : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ}
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar s τ₀ : ℝ} {a b : ℕ} (c : ℝ)
    (hInner : ∀ X α, inner ℝ (g X α) X.2 =
      J X * Real.cos (2 * α) + K X * Real.sin (2 * α) + c * (X.1 2 * X.2 2))
    (hJCont : Continuous (fun τ ↦ J (rStar (s + τ), vStar (s + τ))))
    (hKCont : Continuous (fun τ ↦ K (rStar (s + τ), vStar (s + τ))))
    (hJNeg : ∀ τ ∈ Set.Icc (0 : ℝ) (TStar / 2),
      J (rStar (s + TStar - τ), vStar (s + TStar - τ)) = -J (rStar (s + τ), vStar (s + τ)))
    (hKEq : ∀ τ ∈ Set.Icc (0 : ℝ) (TStar / 2),
      K (rStar (s + TStar - τ), vStar (s + TStar - τ)) = K (rStar (s + τ), vStar (s + τ)))
    (hr : Function.Periodic rStar TStar) (hDeriv : ∀ t, HasDerivAt rStar (vStar t) t)
    (hvCont : Continuous vStar) (hCoprime : Nat.Coprime a b)
    (hRes : (a : ℝ) * TStar = (b : ℝ) * Real.pi) :
    melnikovIntegral g rStar vStar ((a : ℝ) * TStar) s τ₀ =
      2 * hr4bpMelnikovFactorA a τ₀ * ∫ τ in (0 : ℝ)..(TStar / 2),
        (K (rStar (s + τ), vStar (s + τ)) * Real.cos (2 * τ) -
          J (rStar (s + τ), vStar (s + τ)) * Real.sin (2 * τ)) := by
  have hT : 0 ≤ TStar := nonneg_period_of_coprime_res hCoprime hRes
  have hv : Function.Periodic vStar TStar := periodic_vel_of_deriv hDeriv hr
  have hrCont : Continuous rStar := Differentiable.continuous fun t ↦ (hDeriv t).differentiableAt
  have hzCont : Continuous (fun τ ↦ rStar (s + τ) 2 * vStar (s + τ) 2) :=
    ((PiLp.continuous_apply 2 _ 2).comp (hrCont.comp (continuous_const.add continuous_id))).mul
      ((PiLp.continuous_apply 2 _ 2).comp (hvCont.comp (continuous_const.add continuous_id)))
  let φ : ℕ → ℝ → ℝ := fun k τ ↦
    J (rStar (s + τ), vStar (s + τ)) * Real.cos (2 * (τ₀ + (k : ℝ) * TStar + τ)) +
      K (rStar (s + τ), vStar (s + τ)) * Real.sin (2 * (τ₀ + (k : ℝ) * TStar + τ))
  have hφCont (k : ℕ) : Continuous (φ k) := by
    dsimp only [φ]; exact (hJCont.mul (by fun_prop)).add (hKCont.mul (by fun_prop))
  have hφReflCont (k : ℕ) : Continuous (fun τ ↦ φ k (TStar - τ)) := by have := hφCont k; fun_prop
  have hIntAll (u w : ℝ) : IntervalIntegrable
      (fun τ ↦ inner ℝ (g (rStar (s + τ), vStar (s + τ)) (τ₀ + τ)) (vStar (s + τ)))
      MeasureTheory.volume u w := by
    rw [show (fun τ ↦ inner ℝ (g (rStar (s + τ), vStar (s + τ)) (τ₀ + τ)) (vStar (s + τ))) =
      fun τ ↦ φ 0 τ + c * (rStar (s + τ) 2 * vStar (s + τ) 2) by ext τ; rw [hInner]; simp [φ]]
    exact ((hφCont 0).add (hzCont.const_mul c)).intervalIntegrable u w
  rw [melnikovIntegral_eq_sum_periods hr hv hIntAll a]
  have hPeriodEq (k : ℕ) : (∫ τ in (0 : ℝ)..TStar,
        inner ℝ (g (rStar (s + τ), vStar (s + τ)) (τ₀ + τ + (k : ℝ) * TStar)) (vStar (s + τ))) =
      ∫ τ in (0 : ℝ)..(TStar / 2), (φ k τ + φ k (TStar - τ)) := by
    have hCongr (τ : ℝ) : inner ℝ (g (rStar (s + τ), vStar (s + τ)) (τ₀ + τ + (k : ℝ) * TStar))
        (vStar (s + τ)) = φ k τ + c * (rStar (s + τ) 2 * vStar (s + τ) 2) := by
      rw [hInner]; dsimp only [φ]
      rw [show τ₀ + τ + (k : ℝ) * TStar = τ₀ + (k : ℝ) * TStar + τ by ring]
    have hz1 : (∫ τ in (0 : ℝ)..TStar, rStar (s + τ) 2 * vStar (s + τ) 2) = 0 := by
      simpa using integral_z_mul_vel_two_eq_zero hr hDeriv hvCont 1 s
    have hRefl : (∫ τ in (TStar / 2)..TStar, φ k τ) =
        ∫ τ in (0 : ℝ)..(TStar / 2), φ k (TStar - τ) := by
      have hSub := intervalIntegral.integral_comp_sub_left (φ k) TStar (a := 0) (b := TStar / 2)
      rwa [sub_zero, show TStar - TStar / 2 = TStar / 2 by ring, eq_comm] at hSub
    rw [intervalIntegral.integral_congr fun τ _ ↦ hCongr τ,
      intervalIntegral.integral_add ((hφCont k).intervalIntegrable _ _)
        ((hzCont.const_mul c).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hz1, mul_zero, add_zero,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((hφCont k).intervalIntegrable 0 (TStar / 2))
        ((hφCont k).intervalIntegrable (TStar / 2) TStar), hRefl,
      ← intervalIntegral.integral_add ((hφCont k).intervalIntegrable _ _)
        ((hφReflCont k).intervalIntegrable _ _)]
  simp_rw [hPeriodEq]
  rw [← intervalIntegral.integral_finsetSum fun k _ ↦ by
    have := hφCont k; have := hφReflCont k
    exact (by fun_prop : Continuous fun τ ↦ φ k τ + φ k (TStar - τ)).intervalIntegrable _ _]
  refine (intervalIntegral.integral_congr fun τ hτu ↦ ?_).trans
    (intervalIntegral.integral_const_mul _ _)
  have hτ : τ ∈ Set.Icc (0 : ℝ) (TStar / 2) := by rwa [Set.uIcc_of_le (by positivity)] at hτu
  obtain ⟨hCos, hSin⟩ := sum_paired_harmonics_eq_factorA hCoprime hRes τ₀ τ
  have hTerm (k : ℕ) : φ k τ + φ k (TStar - τ) =
      J (rStar (s + τ), vStar (s + τ)) * (Real.cos (2 * (τ₀ + (k : ℝ) * TStar + τ)) -
          Real.cos (2 * (τ₀ + ((k + 1 : ℕ) : ℝ) * TStar - τ))) +
        K (rStar (s + τ), vStar (s + τ)) * (Real.sin (2 * (τ₀ + (k : ℝ) * TStar + τ)) +
          Real.sin (2 * (τ₀ + ((k + 1 : ℕ) : ℝ) * TStar - τ))) := by
    dsimp only [φ]; rw [show s + (TStar - τ) = s + TStar - τ by ring,
      show τ₀ + (k : ℝ) * TStar + (TStar - τ) = τ₀ + ((k + 1 : ℕ) : ℝ) * TStar - τ by
        push_cast; ring, hJNeg τ hτ, hKEq τ hτ]; ring
  simp_rw [hTerm]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hCos, hSin]
  ring

section HalfPeriodFactorizationHasDerivAt
variable {μ TStar : ℝ} {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : ℕ} {s : ℝ}
  (hr : Function.Periodic rStar TStar) (hDeriv : ∀ t, HasDerivAt rStar (vStar t) t)
  (hvCont : Continuous vStar) (h1 : ∀ t, cr3bpPrimaryVec1 μ (rStar t) ≠ 0)
  (h2 : ∀ t, cr3bpPrimaryVec2 μ (rStar t) ≠ 0) (hSym : IsHalfPeriodSymmetric rStar vStar TStar s)
  (hCoprime : Nat.Coprime a b) (hRes : (a : ℝ) * TStar = (b : ℝ) * Real.pi)
include hr hDeriv hvCont h1 h2 hSym hCoprime hRes

/-- Half-period factorization `M(s, τ₀) = 2 A B₂` for `hr4bpPerturbH2 μ` on `C¹` orbits. -/
theorem melnikovIntegral_hr4bpPerturbH2_eq_two_mul_of_isHalfPeriodSymmetric_hasDerivAt (τ₀ : ℝ) :
    melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar ((a : ℝ) * TStar) s τ₀ =
      2 * hr4bpMelnikovFactorA a τ₀ * hr4bpMelnikovHalfIntegralB2 μ rStar vStar TStar s := by
  have hT := nonneg_period_of_coprime_res hCoprime hRes
  obtain ⟨_, hJCont, hKCont, _, _⟩ := continuous_hr4bpMelnikovJK_along
    ((Differentiable.continuous fun t ↦ (hDeriv t).differentiableAt).comp
      (continuous_const.add continuous_id))
    (hvCont.comp (continuous_const.add continuous_id)) (fun τ ↦ h1 (s + τ)) (fun τ ↦ h2 (s + τ))
  rw [hr4bpMelnikovHalfIntegralB2_def]
  exact melnikovIntegral_eq_two_mul_factorA_unified (-1)
    (fun X α ↦ by rw [inner_hr4bpPerturbH2_vel]; ring) hJCont hKCont
    (fun _ hτ ↦ hSym.hr4bpMelnikovJ2_eq_neg hT hDeriv μ hτ)
    (fun _ hτ ↦ hSym.hr4bpMelnikovK2_eq hT hDeriv μ hτ) hr hDeriv hvCont hCoprime hRes
/-- Half-period factorization `M(s, τ₀) = 2 A B₃` for `hr4bpPerturbH3 μ` on `C¹` orbits. -/
theorem melnikovIntegral_hr4bpPerturbH3_eq_two_mul_of_isHalfPeriodSymmetric_hasDerivAt (τ₀ : ℝ) :
    melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar ((a : ℝ) * TStar) s τ₀ =
      2 * hr4bpMelnikovFactorA a τ₀ * hr4bpMelnikovHalfIntegralB3 μ rStar vStar TStar s := by
  have hT := nonneg_period_of_coprime_res hCoprime hRes
  obtain ⟨_, _, _, hJCont, hKCont⟩ := continuous_hr4bpMelnikovJK_along
    ((Differentiable.continuous fun t ↦ (hDeriv t).differentiableAt).comp
      (continuous_const.add continuous_id))
    (hvCont.comp (continuous_const.add continuous_id)) (fun τ ↦ h1 (s + τ)) (fun τ ↦ h2 (s + τ))
  rw [hr4bpMelnikovHalfIntegralB3_def]
  exact melnikovIntegral_eq_two_mul_factorA_unified 0
    (fun X α ↦ by rw [inner_hr4bpPerturbH3_vel]; ring) hJCont hKCont
    (fun _ hτ ↦ hSym.hr4bpMelnikovJ3_eq_neg hT hDeriv μ hτ)
    (fun _ hτ ↦ hSym.hr4bpMelnikovK3_eq hT hDeriv μ hτ) hr hDeriv hvCont hCoprime hRes
end HalfPeriodFactorizationHasDerivAt

section Cr3bpHalfPeriodFactorization
variable {μ TStar : ℝ} {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)}
  (hsol : IsCr3bpSolution μ rStar vStar) (hr : Function.Periodic rStar TStar)
include hsol hr

/-- Half-period factorization `M(s, τ₀) = 2 A B₂` for `hr4bpPerturbH2 μ` on CR3BP orbits. -/
theorem melnikovIntegral_hr4bpPerturbH2_eq_two_mul_of_isHalfPeriodSymmetric {a b : ℕ} {s : ℝ}
    (hSym : IsHalfPeriodSymmetric rStar vStar TStar s)
    (hCoprime : Nat.Coprime a b) (hRes : (a : ℝ) * TStar = (b : ℝ) * Real.pi) (τ₀ : ℝ) :
    melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar ((a : ℝ) * TStar) s τ₀ =
      2 * hr4bpMelnikovFactorA a τ₀ * hr4bpMelnikovHalfIntegralB2 μ rStar vStar TStar s :=
  melnikovIntegral_hr4bpPerturbH2_eq_two_mul_of_isHalfPeriodSymmetric_hasDerivAt hr
    hsol.hasDerivAt_pos hsol.continuous_vel hsol.primaryVec1_ne_zero hsol.primaryVec2_ne_zero
    hSym hCoprime hRes τ₀
/-- Half-period factorization `M(s, τ₀) = 2 A B₃` for `hr4bpPerturbH3 μ` on CR3BP orbits. -/
theorem melnikovIntegral_hr4bpPerturbH3_eq_two_mul_of_isHalfPeriodSymmetric {a b : ℕ} {s : ℝ}
    (hSym : IsHalfPeriodSymmetric rStar vStar TStar s)
    (hCoprime : Nat.Coprime a b) (hRes : (a : ℝ) * TStar = (b : ℝ) * Real.pi) (τ₀ : ℝ) :
    melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar ((a : ℝ) * TStar) s τ₀ =
      2 * hr4bpMelnikovFactorA a τ₀ * hr4bpMelnikovHalfIntegralB3 μ rStar vStar TStar s :=
  melnikovIntegral_hr4bpPerturbH3_eq_two_mul_of_isHalfPeriodSymmetric_hasDerivAt hr
    hsol.hasDerivAt_pos hsol.continuous_vel hsol.primaryVec1_ne_zero hsol.primaryVec2_ne_zero
    hSym hCoprime hRes τ₀
/-- Zero of `melnikovIntegral (hr4bpPerturbH2 μ)` at `τ₀ = k₁ * (π / 2)` when `TStar = b * π`. -/
theorem melnikovIntegral_hr4bpPerturbH2_eq_zero_of_nat_mul_pi {b : ℕ} {s : ℝ}
    (hSym : IsHalfPeriodSymmetric rStar vStar TStar s) (hRes : TStar = (b : ℝ) * Real.pi)
    (k₁ : ℤ) :
    melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar TStar s ((k₁ : ℝ) * (Real.pi / 2)) = 0 := by
  have h1 : ((1 : ℕ) : ℝ) * TStar = (b : ℝ) * Real.pi := by simpa using hRes
  simpa [show 2 * ((k₁ : ℝ) * (Real.pi / 2)) = (k₁ : ℝ) * Real.pi by ring, Real.sin_int_mul_pi]
    using melnikovIntegral_hr4bpPerturbH2_eq_two_mul_of_isHalfPeriodSymmetric hsol hr hSym
      (Nat.coprime_one_left b) h1 ((k₁ : ℝ) * (Real.pi / 2))
/-- Zero of `melnikovIntegral (hr4bpPerturbH3 μ)` at `τ₀ = k₁ * (π / 2)` when `TStar = b * π`. -/
theorem melnikovIntegral_hr4bpPerturbH3_eq_zero_of_nat_mul_pi {b : ℕ} {s : ℝ}
    (hSym : IsHalfPeriodSymmetric rStar vStar TStar s) (hRes : TStar = (b : ℝ) * Real.pi)
    (k₁ : ℤ) :
    melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar TStar s ((k₁ : ℝ) * (Real.pi / 2)) = 0 := by
  have h1 : ((1 : ℕ) : ℝ) * TStar = (b : ℝ) * Real.pi := by simpa using hRes
  simpa [show 2 * ((k₁ : ℝ) * (Real.pi / 2)) = (k₁ : ℝ) * Real.pi by ring, Real.sin_int_mul_pi]
    using melnikovIntegral_hr4bpPerturbH3_eq_two_mul_of_isHalfPeriodSymmetric hsol hr hSym
      (Nat.coprime_one_left b) h1 ((k₁ : ℝ) * (Real.pi / 2))
/-- Global vanishing of `melnikovIntegral (hr4bpPerturbH2 μ)` when `1 < a` and symmetry holds. -/
theorem melnikovIntegral_hr4bpPerturbH2_eq_zero_of_one_lt_coprime {a b : ℕ} (ha : 1 < a)
    (hCoprime : Nat.Coprime a b) (hRes : (a : ℝ) * TStar = (b : ℝ) * Real.pi)
    (hSym : ∃ s₀, IsHalfPeriodSymmetric rStar vStar TStar s₀) (s' τ₀' : ℝ) :
    melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar ((a : ℝ) * TStar) s' τ₀' = 0 := by
  obtain ⟨s₀, hs₀⟩ := hSym
  rw [show s' = s₀ + (s' - s₀) by ring, melnikovIntegral_shift_orbit hr (hsol.periodic_vel hr)
    (hr4bpPerturbH2_periodic μ) rfl hRes.symm s₀ τ₀' _,
    melnikovIntegral_hr4bpPerturbH2_eq_two_mul_of_isHalfPeriodSymmetric hsol hr hs₀ hCoprime hRes,
    hr4bpMelnikovFactorA_of_ne_one (ne_of_gt ha), mul_zero, zero_mul]
/-- Global vanishing of `melnikovIntegral (hr4bpPerturbH3 μ)` when `1 < a` and symmetry holds. -/
theorem melnikovIntegral_hr4bpPerturbH3_eq_zero_of_one_lt_coprime {a b : ℕ} (ha : 1 < a)
    (hCoprime : Nat.Coprime a b) (hRes : (a : ℝ) * TStar = (b : ℝ) * Real.pi)
    (hSym : ∃ s₀, IsHalfPeriodSymmetric rStar vStar TStar s₀) (s' τ₀' : ℝ) :
    melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar ((a : ℝ) * TStar) s' τ₀' = 0 := by
  obtain ⟨s₀, hs₀⟩ := hSym
  rw [show s' = s₀ + (s' - s₀) by ring, melnikovIntegral_shift_orbit hr (hsol.periodic_vel hr)
    (hr4bpPerturbH3_periodic μ) rfl hRes.symm s₀ τ₀' _,
    melnikovIntegral_hr4bpPerturbH3_eq_two_mul_of_isHalfPeriodSymmetric hsol hr hs₀ hCoprime hRes,
    hr4bpMelnikovFactorA_of_ne_one (ne_of_gt ha), mul_zero, zero_mul]
end Cr3bpHalfPeriodFactorization

section VerticalOrbitVanishing
variable {μ s₀ : ℝ} {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)}
  (hsol : IsCr3bpSolution μ rStar vStar) (hr : Function.Periodic rStar Real.pi)
  (hSym₀ : IsHalfPeriodSymmetric rStar vStar Real.pi s₀)
  (hSym₁ : IsHalfPeriodSymmetric rStar vStar Real.pi (s₀ + Real.pi / 4))
include hsol hr hSym₀ hSym₁

/-- Vertical-orbit vanishing for `hr4bpPerturbH2 μ` when symmetric at both `s₀` and `s₀ + π / 4`. -/
theorem melnikovIntegral_hr4bpPerturbH2_eq_zero_of_pi_add_pi_div_four (s' τ₀' : ℝ) :
    melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar Real.pi s' τ₀' = 0 := by
  have h1 : ((1 : ℕ) : ℝ) * Real.pi = Real.pi := by simp
  exact melnikovIntegral_hr4bpPerturbH2_eq_zero_of_zero_and_add_pi_div_four hsol hr h1 h1
    (by simpa using melnikovIntegral_hr4bpPerturbH2_eq_zero_of_nat_mul_pi hsol hr hSym₀ h1.symm 0)
    (by simpa using melnikovIntegral_hr4bpPerturbH2_eq_zero_of_nat_mul_pi hsol hr hSym₁ h1.symm 0)
    s' τ₀'
/-- Vertical-orbit vanishing for `hr4bpPerturbH3 μ` when symmetric at both `s₀` and `s₀ + π / 4`. -/
theorem melnikovIntegral_hr4bpPerturbH3_eq_zero_of_pi_add_pi_div_four (s' τ₀' : ℝ) :
    melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar Real.pi s' τ₀' = 0 := by
  have h1 : ((1 : ℕ) : ℝ) * Real.pi = Real.pi := by simp
  exact melnikovIntegral_hr4bpPerturbH3_eq_zero_of_zero_and_add_pi_div_four hsol hr h1 h1
    (by simpa using melnikovIntegral_hr4bpPerturbH3_eq_zero_of_nat_mul_pi hsol hr hSym₀ h1.symm 0)
    (by simpa using melnikovIntegral_hr4bpPerturbH3_eq_zero_of_nat_mul_pi hsol hr hSym₁ h1.symm 0)
    s' τ₀'
end VerticalOrbitVanishing

/-! ### 4. Joint Intended-Domain Non-Vacuity Witnesses -/

private lemma melnikovIntegral_hr4bpPerturbH2_keplerEcc_pi_div_four :
    melnikovIntegral (hr4bpPerturbH2 0) keplerEccPos keplerEccVel (2 * Real.pi) 0 (Real.pi / 4) =
      (15 / 32 : ℝ) * Real.pi * keplerSemiMajor ^ 2 := by
  let x : ℝ → ℝ := fun τ ↦ keplerEccPos τ 0; let y : ℝ → ℝ := fun τ ↦ keplerEccPos τ 1
  let dx : ℝ → ℝ := fun τ ↦ keplerEccVel τ 0; let dy : ℝ → ℝ := fun τ ↦ keplerEccVel τ 1
  let Φ : ℝ → ℝ := fun τ ↦
    (3 / 4 : ℝ) * (-(x τ ^ 2 - y τ ^ 2) * Real.sin (2 * τ) - 2 * x τ * y τ * Real.cos (2 * τ))
  let q : ℝ → ℝ := fun τ ↦ (keplerEccPos τ 0 * Real.cos τ - keplerEccPos τ 1 * Real.sin τ) ^ 2 -
    (keplerEccPos τ 0 * Real.sin τ + keplerEccPos τ 1 * Real.cos τ) ^ 2
  let p : ℝ → ℝ := fun τ ↦ inner ℝ
    (hr4bpPerturbH2 0 (keplerEccPos (0 + τ), keplerEccVel (0 + τ)) (Real.pi / 4 + τ))
    (keplerEccVel (0 + τ))
  have hxD (τ : ℝ) : HasDerivAt x (dx τ) τ :=
    hasDerivAt_coord_of_hasDerivAt (isCr3bpSolution_keplerEcc.hasDerivAt_pos τ) 0
  have hyD (τ : ℝ) : HasDerivAt y (dy τ) τ :=
    hasDerivAt_coord_of_hasDerivAt (isCr3bpSolution_keplerEcc.hasDerivAt_pos τ) 1
  have hΦD : ∀ τ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt Φ (p τ - (3 / 2 : ℝ) * q τ) τ := fun τ _ ↦ by
    have h2τ : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 τ :=
      ((hasDerivAt_id' τ).const_mul 2).congr_deriv (by ring)
    have hsin2 : HasDerivAt (fun u ↦ Real.sin (2 * u)) (2 * Real.cos (2 * τ)) τ :=
      ((Real.hasDerivAt_sin (2 * τ)).comp τ h2τ).congr_deriv (by ring)
    have hcos2 : HasDerivAt (fun u ↦ Real.cos (2 * u)) (-2 * Real.sin (2 * τ)) τ :=
      ((Real.hasDerivAt_cos (2 * τ)).comp τ h2τ).congr_deriv (by ring)
    have ht1 := ((((hasDerivAt_pow 2 (x τ)).comp τ (hxD τ)).fun_sub
      ((hasDerivAt_pow 2 (y τ)).comp τ (hyD τ))).fun_neg).mul hsin2
    have ht2 := (((hxD τ).mul (hyD τ)).const_mul 2).mul hcos2
    refine (((ht1.fun_sub ht2).const_mul (3 / 4 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by dsimp [Φ]; ring)).congr_deriv ?_
    have hc : Real.cos (2 * (Real.pi / 4 + τ)) = -Real.sin (2 * τ) := by
      rw [show 2 * (Real.pi / 4 + τ) = 2 * τ + Real.pi / 2 by ring, Real.cos_add,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    have hs : Real.sin (2 * (Real.pi / 4 + τ)) = Real.cos (2 * τ) := by
      rw [show 2 * (Real.pi / 4 + τ) = 2 * τ + Real.pi / 2 by ring, Real.sin_add,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    dsimp only [p, q, x, y, dx, dy]
    rw [zero_add, inner_hr4bpPerturbH2_vel, hr4bpMelnikovJ2_def, hr4bpMelnikovK2_def, hc, hs,
      Real.cos_two_mul' τ, Real.sin_two_mul τ]
    simp only [Function.comp_apply, Pi.mul_apply, Nat.cast_ofNat, keplerEccPos_apply_two,
      keplerEccVel_apply_two, mul_zero, sub_zero]; ring
  have hpInt : IntervalIntegrable p MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_hr4bpPerturbH2_along keplerEccVel isCr3bpSolution_keplerEcc.continuous_pos
      isCr3bpSolution_keplerEcc.primaryVec1_ne_zero isCr3bpSolution_keplerEcc.primaryVec2_ne_zero
      0 (Real.pi / 4)).inner (isCr3bpSolution_keplerEcc.continuous_vel.comp
        (continuous_const.add continuous_id))).intervalIntegrable _ _
  have hqInt : IntervalIntegrable q MeasureTheory.volume 0 (2 * Real.pi) := by
    have hxC : Continuous x :=
      (PiLp.continuous_apply 2 _ 0).comp isCr3bpSolution_keplerEcc.continuous_pos
    have hyC : Continuous y :=
      (PiLp.continuous_apply 2 _ 1).comp isCr3bpSolution_keplerEcc.continuous_pos
    exact (by dsimp only [q]; change Continuous fun τ ↦ (x τ * Real.cos τ - y τ * Real.sin τ) ^ 2 -
      (x τ * Real.sin τ + y τ * Real.cos τ) ^ 2; fun_prop : Continuous q).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦD
    (hpInt.sub (hqInt.const_mul (3 / 2 : ℝ)))
  have hΦPer : Φ (2 * Real.pi) - Φ 0 = 0 := by
    have hPer0 := periodic_keplerEccPos 0; rw [zero_add] at hPer0
    have h4pi : 2 * (2 * Real.pi) = 0 + (2 : ℤ) * (2 * Real.pi) := by push_cast; ring
    simp only [Φ, x, y, hPer0, h4pi, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi,
      mul_zero, Real.sin_zero, Real.cos_zero, sub_self]
  rw [hΦPer, intervalIntegral.integral_sub hpInt (hqInt.const_mul _),
    intervalIntegral.integral_const_mul, show (∫ τ in (0 : ℝ)..(2 * Real.pi), q τ) =
      (5 / 16 : ℝ) * Real.pi * keplerSemiMajor ^ 2 from integral_keplerEcc_quadrupole_eq] at hFTC
  rw [melnikovIntegral_def]; linarith

/-- Closed-form value `(15 / 64) * π * keplerSemiMajor ^ 2` of `hr4bpMelnikovHalfIntegralB2`. -/
theorem hr4bpMelnikovHalfIntegralB2_keplerEcc_eq :
    hr4bpMelnikovHalfIntegralB2 0 keplerEccPos keplerEccVel (2 * Real.pi) 0 =
      (15 / 64 : ℝ) * Real.pi * keplerSemiMajor ^ 2 := by
  have hP3 := melnikovIntegral_hr4bpPerturbH2_eq_two_mul_of_isHalfPeriodSymmetric
    isCr3bpSolution_keplerEcc periodic_keplerEccPos isHalfPeriodSymmetric_keplerEcc
    (Nat.coprime_one_left 2) (by norm_num : ((1 : ℕ) : ℝ) * (2 * Real.pi) = (2 : ℕ) * Real.pi)
    (Real.pi / 4)
  simp only [Nat.cast_one, one_mul, hr4bpMelnikovFactorA_one,
    show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two] at hP3
  rw [melnikovIntegral_hr4bpPerturbH2_keplerEcc_pi_div_four] at hP3; linarith
/-- Strict positivity of `hr4bpMelnikovHalfIntegralB2` along `keplerEccPos`. -/
theorem hr4bpMelnikovHalfIntegralB2_keplerEcc_pos :
    0 < hr4bpMelnikovHalfIntegralB2 0 keplerEccPos keplerEccVel (2 * Real.pi) 0 := by
  rw [hr4bpMelnikovHalfIntegralB2_keplerEcc_eq]; have hA := keplerSemiMajor_pos; positivity
/-- Closed-form formula for `melnikovIntegral (hr4bpPerturbH2 0)` along `keplerEccPos`. -/
theorem melnikovIntegral_hr4bpPerturbH2_keplerEcc_eq (τ₀ : ℝ) :
    melnikovIntegral (hr4bpPerturbH2 0) keplerEccPos keplerEccVel (2 * Real.pi) 0 τ₀ =
      (3 / 2 : ℝ) * Real.sin (2 * τ₀) * ((5 / 16 : ℝ) * Real.pi * keplerSemiMajor ^ 2) := by
  have hP3 := melnikovIntegral_hr4bpPerturbH2_eq_two_mul_of_isHalfPeriodSymmetric
    isCr3bpSolution_keplerEcc periodic_keplerEccPos isHalfPeriodSymmetric_keplerEcc
    (Nat.coprime_one_left 2) (by norm_num : ((1 : ℕ) : ℝ) * (2 * Real.pi) = (2 : ℕ) * Real.pi) τ₀
  simp only [Nat.cast_one, one_mul, hr4bpMelnikovFactorA_one] at hP3
  rw [hP3, hr4bpMelnikovHalfIntegralB2_keplerEcc_eq]; ring

/-- Joint CR3BP non-vacuity witness on the non-constant `2π`-periodic orbit `keplerEccPos`. -/
theorem exists_cr3bp_periodic_orbit_melnikov_ne_zero :
    ∃ rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3),
      IsCr3bpSolution 0 rStar vStar ∧ Function.Periodic rStar (2 * Real.pi) ∧
      rStar 0 ≠ rStar Real.pi ∧ IsHalfPeriodSymmetric rStar vStar (2 * Real.pi) 0 ∧
      Nat.Coprime 1 2 ∧ ((1 : ℕ) : ℝ) * (2 * Real.pi) = ((2 : ℕ) : ℝ) * Real.pi ∧
      0 < hr4bpMelnikovHalfIntegralB2 0 rStar vStar (2 * Real.pi) 0 ∧
      melnikovIntegral (hr4bpPerturbH2 0) rStar vStar (2 * Real.pi) 0 0 = 0 ∧
      melnikovIntegral (hr4bpPerturbH2 0) rStar vStar (2 * Real.pi) 0 (Real.pi / 4) ≠ 0 ∧
      melnikovIntegral (hr4bpPerturbG2 0) rStar vStar (2 * Real.pi) 0 (Real.pi / 4) ≠ 0 := by
  refine ⟨keplerEccPos, keplerEccVel, isCr3bpSolution_keplerEcc, periodic_keplerEccPos,
    keplerEccPos_zero_ne_pi, isHalfPeriodSymmetric_keplerEcc, Nat.coprime_one_left 2, by norm_num,
    hr4bpMelnikovHalfIntegralB2_keplerEcc_pos,
    by simp [melnikovIntegral_hr4bpPerturbH2_keplerEcc_eq], ?_, ?_⟩
  · rw [melnikovIntegral_hr4bpPerturbH2_keplerEcc_pi_div_four]
    exact ne_of_gt (by have hA := keplerSemiMajor_pos; positivity)
  · have hG2 := melnikovIntegral_hr4bpPerturbG2_eq_melnikovIntegral_hr4bpPerturbH2
      isCr3bpSolution_keplerEcc periodic_keplerEccPos 1 0 (Real.pi / 4)
    simp only [Nat.cast_one, one_mul] at hG2
    rw [hG2, melnikovIntegral_hr4bpPerturbH2_keplerEcc_pi_div_four]
    exact ne_of_gt (by have hA := keplerSemiMajor_pos; positivity)

private lemma collinear_tidal_entryA_eq {u₁ u₂ : ℝ} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hDiff : u₁ - u₂ = 1) : (1 / u₁ ^ 3 - 1 / u₂ ^ 3) - 3 * u₁ ^ 2 * (1 / u₁ ^ 5 - 1 / u₂ ^ 5) -
      3 * ((2 * u₁ - 1) / u₂ ^ 5) = 2 / u₂ ^ 3 - 2 / u₁ ^ 3 := by
  have hu₁_eq : u₁ = u₂ + 1 := by linarith
  field_simp [hu₁, hu₂]; rw [hu₁_eq]; ring

/-- Interior-mass-ratio (`μ = 1 / 2 ∈ (0, 1)`) non-vacuity witness for `hr4bpPerturbH3`. -/
theorem exists_interior_mass_periodic_melnikovH3_pos :
    ∃ (μ : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < μ ∧ μ < 1 ∧ ContDiff ℝ (⊤ : ℕ∞) r ∧ (∀ t, HasDerivAt r (v t) t) ∧ v = deriv r ∧
      Function.Periodic r Real.pi ∧ r 0 ≠ r (Real.pi / 2) ∧
      (∀ t, cr3bpPrimaryVec1 μ (r t) ≠ 0) ∧ (∀ t, cr3bpPrimaryVec2 μ (r t) ≠ 0) ∧
      IsHalfPeriodSymmetric r v Real.pi 0 ∧ 0 < hr4bpMelnikovHalfIntegralB3 μ r v Real.pi 0 ∧
      0 < melnikovIntegral (hr4bpPerturbH3 μ) r v Real.pi 0 (Real.pi / 4) := by
  let μ : ℝ := 1 / 2
  let r : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦ (2 + (1 / 2 : ℝ) * Real.cos (2 * τ)) • iHat
  let v : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦ (-Real.sin (2 * τ)) • iHat
  have hDeriv (t : ℝ) : HasDerivAt r (v t) t := by
    have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t :=
      ((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring)
    exact ((((Real.hasDerivAt_cos (2 * t)).comp t h2).const_mul (1 / 2 : ℝ) |>.const_add
      2).congr_deriv (by ring)).smul_const iHat
  have hvCont : Continuous v := by dsimp only [v]; fun_prop
  have hrPer : Function.Periodic r Real.pi := fun τ ↦ by
    simp only [r, show 2 * (τ + Real.pi) = 2 * τ + 2 * Real.pi by ring, Real.cos_add_two_pi]
  let u₁ : ℝ → ℝ := fun τ ↦ (5 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * τ)
  let u₂ : ℝ → ℝ := fun τ ↦ (3 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * τ)
  have hu₁Pos (τ : ℝ) : 0 < u₁ τ := by dsimp only [u₁]; linarith [Real.neg_one_le_cos (2 * τ)]
  have hu₂Pos (τ : ℝ) : 0 < u₂ τ := by dsimp only [u₂]; linarith [Real.neg_one_le_cos (2 * τ)]
  have hR1Norm (τ : ℝ) : ‖cr3bpPrimaryVec1 μ (r τ)‖ = u₁ τ := by
    rw [cr3bpPrimaryVec1_def, ← add_smul, norm_smul, norm_iHat, mul_one, Real.norm_eq_abs,
      show 2 + (1 / 2 : ℝ) * Real.cos (2 * τ) + μ = u₁ τ by dsimp only [μ, u₁]; ring,
      abs_of_pos (hu₁Pos τ)]
  have hR2Norm (τ : ℝ) : ‖cr3bpPrimaryVec2 μ (r τ)‖ = u₂ τ := by
    rw [cr3bpPrimaryVec2_def, ← sub_smul, norm_smul, norm_iHat, mul_one, Real.norm_eq_abs,
      show 2 + (1 / 2 : ℝ) * Real.cos (2 * τ) - (1 - μ) = u₂ τ by dsimp only [μ, u₂]; ring,
      abs_of_pos (hu₂Pos τ)]
  have h1 (t : ℝ) : cr3bpPrimaryVec1 μ (r t) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hR1Norm t]; exact (hu₁Pos t).ne')
  have h2 (t : ℝ) : cr3bpPrimaryVec2 μ (r t) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hR2Norm t]; exact (hu₂Pos t).ne')
  have hSym : IsHalfPeriodSymmetric r v Real.pi 0 := by
    rw [isHalfPeriodSymmetric_iff]; intro τ _
    have hc : Real.cos (2 * (Real.pi - τ)) = Real.cos (2 * τ) := by
      rw [show 2 * (Real.pi - τ) = -(2 * τ) + 2 * Real.pi by ring, Real.cos_add_two_pi,
        Real.cos_neg]
    have hs : -Real.sin (2 * (Real.pi - τ)) = Real.sin (2 * τ) := by
      rw [show 2 * (Real.pi - τ) = -(2 * τ) + 2 * Real.pi by ring, Real.sin_add_two_pi,
        Real.sin_neg, neg_neg]
    simp [r, v, iHat_def, hc, hs]
  have hAPos (τ : ℝ) : 0 < hr4bpMatrixEntryA μ (r τ) := by
    have hxμ : r τ 0 + μ = u₁ τ := by simp [r, μ, u₁, iHat_def]; ring
    rw [hr4bpMatrixEntryA_def, hr4bpKappa_def, hr4bpKappa_def, hR1Norm, hR2Norm, hxμ,
      collinear_tidal_entryA_eq (hu₁Pos τ).ne' (hu₂Pos τ).ne' (by dsimp only [u₁, u₂]; ring),
      sub_pos]
    exact div_lt_div_of_pos_left two_pos (pow_pos (hu₂Pos τ) 3)
      (pow_lt_pow_left₀ (by dsimp only [u₁, u₂]; linarith) (hu₂Pos τ).le (by decide))
  have hB3Pos : 0 < hr4bpMelnikovHalfIntegralB3 μ r v Real.pi 0 := by
    let f : ℝ → ℝ := fun τ ↦ (19 / 24 : ℝ) * hr4bpMatrixEntryA μ (r τ) * Real.sin (2 * τ) ^ 2
    have hfEq (τ : ℝ) : hr4bpMelnikovK3 μ (r (0 + τ), v (0 + τ)) * Real.cos (2 * τ) -
        hr4bpMelnikovJ3 μ (r (0 + τ), v (0 + τ)) * Real.sin (2 * τ) = f τ := by
      rw [zero_add, hr4bpMelnikovK3_def, hr4bpMelnikovJ3_def]
      simp only [f, r, v, μ, iHat_def, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring
    have hACont := (continuous_hr4bpMelnikovJK_along
      (Differentiable.continuous fun t ↦ (hDeriv t).differentiableAt) hvCont h1 h2).1
    have hfCont : Continuous f := by dsimp only [f]; fun_prop
    rw [hr4bpMelnikovHalfIntegralB3_def, intervalIntegral.integral_congr fun τ _ ↦ hfEq τ]
    refine intervalIntegral.integral_pos (half_pos Real.pi_pos) hfCont.continuousOn
      (fun τ _ ↦ mul_nonneg (mul_nonneg (by norm_num) (hAPos τ).le) (sq_nonneg _))
      ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    dsimp only [f]
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, one_pow, mul_one]
    exact mul_pos (by norm_num) (hAPos (Real.pi / 4))
  refine ⟨μ, r, v, by norm_num [μ], by norm_num [μ], by dsimp only [r]; fun_prop, hDeriv,
    funext fun t ↦ (hDeriv t).deriv.symm, hrPer, ?_, h1, h2, hSym, hB3Pos, ?_⟩
  · intro heq; have hc := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) heq
    simp only [r, iHat_def, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one, mul_zero,
      Real.cos_zero, show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi] at hc; norm_num at hc
  · have hP3 := melnikovIntegral_hr4bpPerturbH3_eq_two_mul_of_isHalfPeriodSymmetric_hasDerivAt
      hrPer hDeriv hvCont h1 h2 hSym (Nat.coprime_one_left 1)
      (rfl : ((1 : ℕ) : ℝ) * Real.pi = (1 : ℕ) * Real.pi) (Real.pi / 4)
    simp only [Nat.cast_one, one_mul, hr4bpMelnikovFactorA_one,
      show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two] at hP3; linarith

end Papers.arxiv_2402_19181

end

end
