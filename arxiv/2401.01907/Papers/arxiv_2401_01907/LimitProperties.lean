module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alves, "On a version of the Problem B
   of Mahler involving derivatives", arXiv:2401.01907, https://arxiv.org/abs/2401.01907, DOI:
   https://doi.org/10.46298/cm.12784. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.CasoratiWeierstrass
public import Papers.arxiv_2401_01907.Construction
import PaperLib.Analysis.Complex.WeightedBanach.MoebiusKernels
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Limit Function Properties, Arithmetic Behavior, Uncountability, and Local Inverses

This module constructs the entire limit function `limitFun c₁ s z := ∑' n, seqTerm c₁ s n z`
from the inductive polynomial sequence `seqPoly c₁ s n` and proves all properties needed for
the main theorems of `arXiv:2401.01907`:

* Uniform convergence of `seqPoly c₁ s n` on every ball `Metric.ball 0 R`, locally uniform
  convergence on `ℂ` of all `j`-th derivatives, entirety, rational Taylor coefficients, and
  transcendence (`limitFun_isTranscendentalEntire`).
* Algebraic image (`iteratedDeriv j f '' ℚbar = ℚbar`) and algebraic preimage
  (`(iteratedDeriv j f) ⁻¹' ℚbar = ℚbar`) for every `j : ℕ`, using Hurwitz's theorem
  (`hurwitz_ball`) and countable circle avoidance (`exists_radius_avoiding_countable`).
* Injectivity of `s ↦ limitFun c₁ s` (`limitFun_injective`), yielding uncountably many such
  functions.
* Analytic local inverse on a ball around `0` for `c₁ = -1` (`exists_stackel_local_inverse`).

## Main declarations

* `Papers.arxiv_2401_01907.limitFun`: the limit function `∑' n, seqTerm c₁ s n z`.
* `Papers.arxiv_2401_01907.limitFun_isTranscendentalEntire`: `limitFun c₁ s` is transcendental
  entire.
* `Papers.arxiv_2401_01907.limitFun_hasRationalCoeffs`: `limitFun c₁ s` has rational Taylor
  coefficients at `0`.
* `Papers.arxiv_2401_01907.iteratedDeriv_limitFun_image_eq`:
  `iteratedDeriv j (limitFun c₁ s) '' algebraicComplex = algebraicComplex`.
* `Papers.arxiv_2401_01907.iteratedDeriv_limitFun_preimage_eq`:
  `iteratedDeriv j (limitFun c₁ s) ⁻¹' algebraicComplex = algebraicComplex`.
* `Papers.arxiv_2401_01907.limitFun_injective`: `Function.Injective (limitFun c₁)`.
* `Papers.arxiv_2401_01907.exists_stackel_local_inverse`: Stäckel's local analytic inverse
  theorem on an open ball around `0` for `c₁ = -1`.
-/

public section

namespace Papers.arxiv_2401_01907

open Complex Filter Metric Polynomial Set Topology
open scoped Topology

/-! ### Limit Function and Locally Uniform Convergence -/

/-- The limit entire function `f(z) = ∑_{n=0}^∞ seqTerm c₁ s n z` (`z² + ∑_{n≥2} ε_n z^{n+1} P_n(z)`
when `c₁ = 0`). -/
noncomputable def limitFun (c₁ : ℚ) (s : ℕ → Bool) (z : ℂ) : ℂ :=
  ∑' n : ℕ, seqTerm c₁ s n z

/-- Definitional formula for `limitFun`. -/
theorem limitFun_def (c₁ : ℚ) (s : ℕ → Bool) (z : ℂ) :
    limitFun c₁ s z = ∑' n : ℕ, seqTerm c₁ s n z := by
  rfl

private noncomputable def seqTermPoly (c₁ : ℚ) (s : ℕ → Bool) : ℕ → ℂ[X]
  | 0 => 0
  | 1 => seqPoly c₁ s 1
  | n + 2 => C (seqEps c₁ s (n + 2)) * X ^ (n + 3) * seqMultPoly c₁ s (n + 2)

private lemma seqTerm_eq_eval_seqTermPoly (c₁ : ℚ) (s : ℕ → Bool) (n : ℕ) (z : ℂ) :
    seqTerm c₁ s n z = (seqTermPoly c₁ s n).eval z := by
  rcases n with _ | _ | n
  · simp [seqTermPoly]
  · simp [seqTermPoly]
  · simp [seqTermPoly]

private lemma norm_seqTerm_le_half_pow (c₁ : ℚ) (s : ℕ → Bool) (R : ℝ) {n : ℕ}
    (hn : max 2 (Nat.ceil (2 * max 1 R)) ≤ n) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    ‖seqTerm c₁ s n z‖ ≤ (1 / 2 : ℝ) ^ n := by
  set R' : ℝ := max 1 R
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn_ceil : Nat.ceil (2 * R') ≤ n := (le_max_right _ _).trans hn
  have hterm : seqTerm c₁ s n z =
      seqEps c₁ s n * z ^ (n + 1) * (seqMultPoly c₁ s n).eval z :=
    seqTerm_of_two_le c₁ s hn2 z
  have hzR' : ‖z‖ ≤ R' := (mem_ball_zero_iff.mp hz).le.trans (le_max_right 1 R)
  have hmax1 : max 1 ‖z‖ ≤ R' := max_le (le_max_left 1 R) hzR'
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_left 1 R)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hP_l1 : 0 < (seqMultPoly c₁ s n).l1Norm :=
    l1Norm_pos_of_ne_zero (seqMultPoly_ne_zero c₁ s n)
  have heps := (seqEps_norm_bound c₁ s hn2).2
  set L : ℝ := (seqMultPoly c₁ s n).l1Norm
  set d : ℕ := (seqMultPoly c₁ s n).natDegree
  have hzpow : ‖z‖ ^ (n + 1) ≤ R' ^ (n + 1) :=
    pow_le_pow_left₀ (norm_nonneg z) hzR' (n + 1)
  have hPeval : ‖(seqMultPoly c₁ s n).eval z‖ ≤ L * R' ^ d := by
    calc
      ‖(seqMultPoly c₁ s n).eval z‖ ≤ L * max 1 ‖z‖ ^ d :=
        (seqMultPoly c₁ s n).norm_eval_le_l1Norm_mul z
      _ ≤ L * R' ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax1 d) hP_l1.le
  have hprod : ‖z‖ ^ (n + 1) * ‖(seqMultPoly c₁ s n).eval z‖ ≤ R' ^ (n + 1) * (L * R' ^ d) :=
    mul_le_mul hzpow hPeval (norm_nonneg _) (by positivity)
  have hmain : ‖seqTerm c₁ s n z‖ ≤ (R' / (n : ℝ)) ^ (n + 1 + d) := by
    calc
      ‖seqTerm c₁ s n z‖
          = ‖seqEps c₁ s n‖ * (‖z‖ ^ (n + 1) * ‖(seqMultPoly c₁ s n).eval z‖) := by
            rw [hterm, norm_mul, norm_mul, norm_pow, mul_assoc]
      _ ≤ (1 / (L * (n : ℝ) ^ (n + 1 + d))) * (R' ^ (n + 1) * (L * R' ^ d)) :=
            mul_le_mul heps.le hprod (by positivity) (by positivity)
      _ = (R' / (n : ℝ)) ^ (n + 1 + d) := by
            rw [div_pow, pow_add R' (n + 1) d, pow_add (n : ℝ) (n + 1) d]
            field_simp [hP_l1.ne', hn_pos.ne']
  have hdiv_half : R' / (n : ℝ) ≤ 1 / 2 := by
    have hceil : 2 * R' ≤ (n : ℝ) := (Nat.le_ceil (2 * R')).trans (by exact_mod_cast hn_ceil)
    rw [div_le_div_iff₀ hn_pos zero_lt_two]
    linarith
  have hle_one : R' / (n : ℝ) ≤ 1 := hdiv_half.trans (by norm_num)
  calc
    ‖seqTerm c₁ s n z‖ ≤ (R' / (n : ℝ)) ^ (n + 1 + d) := hmain
    _ ≤ (R' / (n : ℝ)) ^ n := pow_le_pow_of_le_one (by positivity) hle_one (by omega)
    _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hdiv_half n

/-- On every ball `Metric.ball 0 R`, the approximating polynomials `seqPoly c₁ s n` converge
uniformly to `limitFun c₁ s`. -/
theorem limitFun_tendstoUniformlyOn_ball (c₁ : ℚ) (s : ℕ → Bool) (R : ℝ) :
    TendstoUniformlyOn (fun n z ↦ (seqPoly c₁ s n).eval z) (limitFun c₁ s) atTop
      (ball (0 : ℂ) R) := by
  set R' : ℝ := max 1 R
  set N : ℕ := max 2 (Nat.ceil (2 * R'))
  let u : ℕ → ℝ := fun n ↦
    if n < N then
      (seqTermPoly c₁ s n).l1Norm * R' ^ (seqTermPoly c₁ s n).natDegree
    else (1 / 2 : ℝ) ^ n
  have hu : Summable u := by
    have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine (summable_nat_add_iff N).mp ?_
    refine ((summable_nat_add_iff N).mpr hgeom).congr fun n ↦ ?_
    have hn_not : ¬ (n + N < N) := by omega
    simp only [u, hn_not, ↓reduceIte]
  have hle : ∀ (n : ℕ) (z : ℂ), z ∈ ball (0 : ℂ) R → ‖seqTerm c₁ s n z‖ ≤ u n := by
    intro n z hz
    by_cases hn : n < N
    · simp only [u, hn, ↓reduceIte, seqTerm_eq_eval_seqTermPoly]
      have hzR' : ‖z‖ ≤ R' := (mem_ball_zero_iff.mp hz).le.trans (le_max_right 1 R)
      have hmax1 : max 1 ‖z‖ ≤ R' := max_le (le_max_left 1 R) hzR'
      calc
        ‖(seqTermPoly c₁ s n).eval z‖
            ≤ (seqTermPoly c₁ s n).l1Norm * max 1 ‖z‖ ^ (seqTermPoly c₁ s n).natDegree :=
              (seqTermPoly c₁ s n).norm_eval_le_l1Norm_mul z
        _ ≤ (seqTermPoly c₁ s n).l1Norm * R' ^ (seqTermPoly c₁ s n).natDegree :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) hmax1 _) (seqTermPoly c₁ s n).l1Norm_nonneg
    · have hge : N ≤ n := Nat.le_of_not_lt hn
      simp only [u, hn, ↓reduceIte]
      exact norm_seqTerm_le_half_pow c₁ s R hge hz
  have htsum := tendstoUniformlyOn_tsum hu hle
  have hrange_top : Tendsto (fun n : ℕ ↦ Finset.range (n + 1)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro t
    classical
    refine ⟨t.sup id, fun n hn x hx ↦ Finset.mem_range.mpr ?_⟩
    have hx_le : x ≤ t.sup id := Finset.le_sup (f := id) hx
    omega
  rw [Metric.tendstoUniformlyOn_iff] at htsum ⊢
  intro ε hε
  filter_upwards [eventually_ge_atTop 1, hrange_top.eventually (htsum ε hε)] with
    n hn1 hn z hz
  have h := hn z hz
  rwa [limitFun_def, ← seqTerm_sum_eq_seqPoly c₁ s hn1 z]

/-- The approximating polynomials `seqPoly c₁ s n` converge locally uniformly on `ℂ` to
`limitFun c₁ s`. -/
theorem limitFun_tendstoLocallyUniformlyOn (c₁ : ℚ) (s : ℕ → Bool) :
    TendstoLocallyUniformlyOn (fun n z ↦ (seqPoly c₁ s n).eval z) (limitFun c₁ s) atTop univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  exact (limitFun_tendstoUniformlyOn_ball c₁ s (R + 1)).mono
    (hKR.trans (Metric.closedBall_subset_ball (by linarith)))

/-- The limit function `limitFun c₁ s` is entire. -/
theorem limitFun_differentiable (c₁ : ℚ) (s : ℕ → Bool) :
    Differentiable ℂ (limitFun c₁ s) := by
  rw [← differentiableOn_univ]
  refine (limitFun_tendstoLocallyUniformlyOn c₁ s).differentiableOn
    (Eventually.of_forall fun n ↦ (seqPoly c₁ s n).differentiable.differentiableOn) isOpen_univ

/-- All `j`-th derivatives of `seqPoly c₁ s n` converge locally uniformly on `ℂ` to
`iteratedDeriv j (limitFun c₁ s)`. -/
theorem limitFun_iteratedDeriv_tendstoLocallyUniformlyOn (c₁ : ℚ) (s : ℕ → Bool) (j : ℕ) :
    TendstoLocallyUniformlyOn (fun n z ↦ (derivative^[j] (seqPoly c₁ s n)).eval z)
      (iteratedDeriv j (limitFun c₁ s)) atTop univ := by
  have h := (limitFun_tendstoLocallyUniformlyOn c₁ s).iteratedDeriv
    (Eventually.of_forall fun n ↦ (seqPoly c₁ s n).differentiable.differentiableOn)
    isOpen_univ j
  simpa only [Polynomial.iteratedDeriv] using h

/-- Pointwise convergence of the `j`-th derivatives of `seqPoly c₁ s n` to
`iteratedDeriv j (limitFun c₁ s)` everywhere on `ℂ`. -/
theorem limitFun_iteratedDeriv_tendsto_at (c₁ : ℚ) (s : ℕ → Bool) (j : ℕ) (z : ℂ) :
    Tendsto (fun n ↦ (derivative^[j] (seqPoly c₁ s n)).eval z) atTop
      (𝓝 (iteratedDeriv j (limitFun c₁ s) z)) :=
  (limitFun_iteratedDeriv_tendstoLocallyUniformlyOn c₁ s j).tendsto_at (mem_univ z)

/-! ### Taylor Coefficients, Rationality, Transcendence, and Injectivity -/

/-- The `h`-th Taylor coefficient of `limitFun c₁ s` at `0` stabilizes to that of
`seqPoly c₁ s (max h 1)`. -/
theorem limitFun_iteratedDeriv_zero_div_factorial (c₁ : ℚ) (s : ℕ → Bool) (h : ℕ) :
    iteratedDeriv h (limitFun c₁ s) 0 / (Nat.factorial h : ℂ) =
      (seqPoly c₁ s (max h 1)).coeff h := by
  have ht := limitFun_iteratedDeriv_tendsto_at c₁ s h 0
  have hev : ∀ n ≥ max h 1,
      (derivative^[h] (seqPoly c₁ s n)).eval 0 =
        (Nat.factorial h : ℂ) * (seqPoly c₁ s (max h 1)).coeff h := by
    intro n hn
    have h1 := Polynomial.iteratedDeriv_eval_zero (seqPoly c₁ s n) h
    rw [Polynomial.iteratedDeriv] at h1
    dsimp only at h1
    rw [h1, seqPoly_coeff_eq_of_le c₁ s (le_max_right h 1) hn (by omega)]
  have hc : Tendsto (fun n ↦ (derivative^[h] (seqPoly c₁ s n)).eval 0) atTop
      (𝓝 ((Nat.factorial h : ℂ) * (seqPoly c₁ s (max h 1)).coeff h)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max h 1, fun n hn ↦ (hev n hn).symm⟩)
  have heq : iteratedDeriv h (limitFun c₁ s) 0 =
      (Nat.factorial h : ℂ) * (seqPoly c₁ s (max h 1)).coeff h :=
    tendsto_nhds_unique ht hc
  have hfac : (Nat.factorial h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h)
  rw [heq, mul_div_cancel_left₀ _ hfac]

/-- The limit function `limitFun c₁ s` vanishes at `0`. -/
theorem limitFun_zero (c₁ : ℚ) (s : ℕ → Bool) : limitFun c₁ s 0 = 0 := by
  have h := limitFun_iteratedDeriv_zero_div_factorial c₁ s 0
  simpa [seqPoly_coeff_zero] using h

/-- The derivative of `limitFun c₁ s` at `0` equals `(c₁ : ℂ)`. -/
theorem limitFun_deriv_zero (c₁ : ℚ) (s : ℕ → Bool) : deriv (limitFun c₁ s) 0 = (c₁ : ℂ) := by
  have h := limitFun_iteratedDeriv_zero_div_factorial c₁ s 1
  simpa [seqPoly_coeff_one] using h

/-- Every Taylor coefficient of `limitFun c₁ s` at `0` of order `h ≥ 2` is a nonzero rational
number. -/
theorem limitFun_taylor_coeff_rat_ne_zero (c₁ : ℚ) (s : ℕ → Bool) {h : ℕ} (hh : 2 ≤ h) :
    (iteratedDeriv h (limitFun c₁ s) 0 / (Nat.factorial h : ℂ)) ∈ Set.range ((↑) : ℚ → ℂ) ∧
      iteratedDeriv h (limitFun c₁ s) 0 / (Nat.factorial h : ℂ) ≠ 0 := by
  rw [limitFun_iteratedDeriv_zero_div_factorial, show max h 1 = h by omega]
  exact seqPoly_coeff_rat_ne_zero c₁ s (by omega) hh (by omega)

/-- The limit function `limitFun c₁ s` is entire with rational Taylor coefficients at `0`. -/
theorem limitFun_hasRationalCoeffs (c₁ : ℚ) (s : ℕ → Bool) :
    HasRationalCoeffs (limitFun c₁ s) := by
  rw [hasRationalCoeffs_iff]
  refine ⟨limitFun_differentiable c₁ s, fun h ↦ ?_⟩
  rcases h with _ | _ | h'
  · rw [limitFun_iteratedDeriv_zero_div_factorial]
    simp [seqPoly_coeff_zero]
  · rw [limitFun_iteratedDeriv_zero_div_factorial]
    simp [seqPoly_coeff_one]
  · exact (limitFun_taylor_coeff_rat_ne_zero c₁ s (by omega)).1

/-- The limit function `limitFun c₁ s` is transcendental entire. -/
theorem limitFun_isTranscendentalEntire (c₁ : ℚ) (s : ℕ → Bool) :
    Complex.IsTranscendentalEntire (limitFun c₁ s) := by
  rw [Complex.isTranscendentalEntire_iff]
  refine ⟨limitFun_differentiable c₁ s, fun p hp ↦ ?_⟩
  set h : ℕ := max 2 (p.natDegree + 1)
  have hne := (limitFun_taylor_coeff_rat_ne_zero c₁ s (h := h) (le_max_left 2 _)).2
  have hzero : iteratedDeriv h (limitFun c₁ s) 0 = 0 := by
    rw [hp]
    have h1 := Polynomial.iteratedDeriv_eval_zero p h
    rw [h1, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [hzero, zero_div] at hne
  exact hne rfl

/-- The Taylor series of `limitFun c₁ s` at `0` converges everywhere on `ℂ` to
`limitFun c₁ s`. -/
theorem limitFun_hasSum_taylorSeries (c₁ : ℚ) (s : ℕ → Bool) (z : ℂ) :
    HasSum (fun h : ℕ ↦ (iteratedDeriv h (limitFun c₁ s) 0 / (Nat.factorial h : ℂ)) * z ^ h)
      (limitFun c₁ s z) := by
  have h := Complex.hasSum_taylorSeries_of_entire (limitFun_differentiable c₁ s) 0 z
  refine h.congr_fun fun n ↦ ?_
  simp only [sub_zero, smul_eq_mul]
  ring

/-- Distinct binary choice sequences `s ≠ s'` yield distinct limit functions `limitFun c₁ s`. -/
theorem limitFun_injective (c₁ : ℚ) : Function.Injective (limitFun c₁) := by
  intro s s' heq
  by_contra hne
  obtain ⟨k, hk⟩ := exists_seqPoly_coeff_ne_of_ne c₁ hne
  have h1 : (seqPoly c₁ s (k + 2)).coeff (k + 3) =
      iteratedDeriv (k + 3) (limitFun c₁ s) 0 / (Nat.factorial (k + 3) : ℂ) := by
    rw [limitFun_iteratedDeriv_zero_div_factorial, show max (k + 3) 1 = k + 3 by omega]
    exact (seqPoly_coeff_eq_of_le c₁ s (by omega) (by omega) le_rfl).symm
  have h2 : (seqPoly c₁ s' (k + 2)).coeff (k + 3) =
      iteratedDeriv (k + 3) (limitFun c₁ s') 0 / (Nat.factorial (k + 3) : ℂ) := by
    rw [limitFun_iteratedDeriv_zero_div_factorial, show max (k + 3) 1 = k + 3 by omega]
    exact (seqPoly_coeff_eq_of_le c₁ s' (by omega) (by omega) le_rfl).symm
  apply hk
  rw [h1, h2, heq]

/-! ### Algebraic Image and Preimage for All Iterated Derivatives -/

private lemma eval_mem_algebraicComplex_of_isRealAlgPoly {P : ℂ[X]} (hP : IsRealAlgPoly P)
    {z : ℂ} (hz : z ∈ algebraicComplex) : P.eval z ∈ algebraicComplex := by
  rw [Polynomial.eval_eq_sum_range]
  refine Finset.sum_induction _ (· ∈ algebraicComplex)
    (fun _ _ ha hb ↦ add_mem_algebraicComplex ha hb) zero_mem_algebraicComplex fun k _ ↦ ?_
  exact mul_mem_algebraicComplex (isRealAlgPoly_coeff_mem_algebraicComplex hP k)
    (pow_mem_algebraicComplex hz k)

/-- Every iterated derivative of `limitFun c₁ s` maps `algebraicComplex` into `algebraicComplex`. -/
theorem iteratedDeriv_limitFun_mem_algebraicComplex (c₁ : ℚ) (s : ℕ → Bool) (j : ℕ)
    {z : ℂ} (hz : z ∈ algebraicComplex) :
    iteratedDeriv j (limitFun c₁ s) z ∈ algebraicComplex := by
  obtain ⟨i, hi, rfl⟩ := exists_algEnum_eq_of_mem_algebraicComplex hz
  set m : ℕ := max i 1 + j + 1
  have ht := limitFun_iteratedDeriv_tendsto_at c₁ s j (algEnum i)
  have hc : Tendsto (fun n ↦ (derivative^[j] (seqPoly c₁ s n)).eval (algEnum i)) atTop
      (𝓝 ((derivative^[j] (seqPoly c₁ s m)).eval (algEnum i))) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m, fun n hn ↦ ?_⟩)
    exact (seqPoly_derivative_iterate_eval_algEnum_eq_of_le c₁ s hi hn).symm
  have heq : iteratedDeriv j (limitFun c₁ s) (algEnum i) =
      (derivative^[j] (seqPoly c₁ s m)).eval (algEnum i) :=
    tendsto_nhds_unique ht hc
  rw [heq]
  exact eval_mem_algebraicComplex_of_isRealAlgPoly
    (isRealAlgPoly_derivative_iterate (seqPoly_isRealAlgPoly c₁ s m) j) hz

/-- Every iterated derivative of `limitFun c₁ s` maps `algebraicComplex` onto `algebraicComplex`. -/
theorem iteratedDeriv_limitFun_image_eq (c₁ : ℚ) (s : ℕ → Bool) (j : ℕ) :
    iteratedDeriv j (limitFun c₁ s) '' algebraicComplex = algebraicComplex := by
  refine Subset.antisymm ?_ fun w hw ↦ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact iteratedDeriv_limitFun_mem_algebraicComplex c₁ s j hz
  · obtain ⟨i, hi, rfl⟩ := exists_algEnum_eq_of_mem_algebraicComplex hw
    obtain ⟨y, hy_alg, hy_eq⟩ := exists_root_seqPoly_stabilized c₁ s i j hi
    refine ⟨y, hy_alg, ?_⟩
    have ht := limitFun_iteratedDeriv_tendsto_at c₁ s j y
    have hc : Tendsto (fun n ↦ (derivative^[j] (seqPoly c₁ s n)).eval y) atTop
        (𝓝 (algEnum i)) :=
      tendsto_const_nhds.congr'
        (eventually_atTop.mpr ⟨max i (max j 1), fun n hn ↦ (hy_eq n hn).symm⟩)
    exact tendsto_nhds_unique ht hc

private lemma iteratedDeriv_limitFun_sub_const_ne_zero (c₁ : ℚ) (s : ℕ → Bool) (j : ℕ)
    (a : ℂ) : ∃ z₀ : ℂ, iteratedDeriv j (limitFun c₁ s) z₀ - a ≠ 0 := by
  by_contra h0
  push Not at h0
  have hconst : iteratedDeriv j (limitFun c₁ s) = fun _ ↦ a :=
    funext fun z ↦ sub_eq_zero.mp (h0 z)
  have hder2 : iteratedDeriv (j + 2) (limitFun c₁ s) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hconst]
    simp
  have hne := (limitFun_taylor_coeff_rat_ne_zero c₁ s (h := j + 2) (by omega)).2
  rw [hder2, zero_div] at hne
  exact hne rfl

private lemma limitFun_iteratedDeriv_analyticOnNhd (c₁ : ℚ) (s : ℕ → Bool) (j : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv j (limitFun c₁ s)) univ := by
  have han : AnalyticOnNhd ℂ (limitFun c₁ s) univ :=
    (limitFun_differentiable c₁ s).differentiableOn.analyticOnNhd isOpen_univ
  induction j with
  | zero => simpa [iteratedDeriv_zero] using han
  | succ k ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    exact (ih z hz).deriv

private lemma countable_preimage_iteratedDeriv_limitFun (c₁ : ℚ) (s : ℕ → Bool) (j : ℕ)
    (a : ℂ) : ({z : ℂ | iteratedDeriv j (limitFun c₁ s) z = a}).Countable := by
  obtain ⟨z₀, hz₀⟩ := iteratedDeriv_limitFun_sub_const_ne_zero c₁ s j a
  have han : AnalyticOnNhd ℂ (fun z ↦ iteratedDeriv j (limitFun c₁ s) z - a) univ :=
    (limitFun_iteratedDeriv_analyticOnNhd c₁ s j).sub analyticOnNhd_const
  have hsub : {z : ℂ | iteratedDeriv j (limitFun c₁ s) z = a} ⊆
      ⋃ k : ℕ, {z ∈ closedBall (0 : ℂ) k | iteratedDeriv j (limitFun c₁ s) z - a = 0} := by
    intro z hz
    refine mem_iUnion.mpr ⟨Nat.ceil ‖z‖, ?_⟩
    refine ⟨mem_closedBall_zero_iff.mpr (Nat.le_ceil ‖z‖), sub_eq_zero.mpr hz⟩
  refine (Set.countable_iUnion fun k ↦ ?_).mono hsub
  exact (AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact han isPreconnected_univ
    (mem_univ z₀) hz₀ (isCompact_closedBall (0 : ℂ) k) (subset_univ _)).countable

/-- The preimage of `algebraicComplex` under every iterated derivative of `limitFun c₁ s` equals
`algebraicComplex`. -/
theorem iteratedDeriv_limitFun_preimage_eq (c₁ : ℚ) (s : ℕ → Bool) (j : ℕ) :
    iteratedDeriv j (limitFun c₁ s) ⁻¹' algebraicComplex = algebraicComplex := by
  refine Subset.antisymm (fun w hw ↦ ?_) fun z hz ↦
    iteratedDeriv_limitFun_mem_algebraicComplex c₁ s j hz
  obtain ⟨i, hi, hi_eq⟩ := exists_algEnum_eq_of_mem_algebraicComplex hw
  set t : ℕ := max 2 (max i (max j (Nat.ceil ‖w‖ + 1)))
  set l : ℕ := max t (max i j)
  have ht2 : 2 ≤ t := le_max_left _ _
  have hw_ball : w ∈ ball (0 : ℂ) (seqRadius c₁ s t) := by
    rw [mem_ball_zero_iff]
    have h1 : ‖w‖ < (Nat.ceil ‖w‖ + 1 : ℝ) := by
      linarith [Nat.le_ceil ‖w‖]
    have h2 : (Nat.ceil ‖w‖ + 1 : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right 2 _))
    exact (h1.trans_le h2).trans (seqRadius_gt c₁ s ht2)
  have hl_deg : j < (seqPoly c₁ s l).natDegree := by
    have := seqPoly_natDegree_ge c₁ s (n := l) (by omega)
    omega
  have hp_ne : derivative^[j] (seqPoly c₁ s l) - C (algEnum i) ≠ 0 :=
    derivative_iterate_sub_C_ne_zero hl_deg (algEnum i)
  suffices hroot : (derivative^[j] (seqPoly c₁ s l)).eval w = algEnum i by
    refine isAlgebraic_of_poly_eval_zero hp_ne (fun k ↦ ?_) (by simp [hroot])
    rw [coeff_sub, coeff_C]
    refine sub_mem_algebraicComplex
      (isRealAlgPoly_coeff_mem_algebraicComplex
        (isRealAlgPoly_derivative_iterate (seqPoly_isRealAlgPoly c₁ s l) j) k) ?_
    split_ifs
    · exact algEnum_mem_algebraicComplex i
    · exact zero_mem_algebraicComplex
  by_contra hw_ne
  classical
  let A : Finset ℂ := (derivative^[j] (seqPoly c₁ s l) - C (algEnum i)).roots.toFinset
  have hw_not_A : w ∉ (A : Set ℂ) := by
    simp only [A, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp_ne, IsRoot.def,
      eval_sub, eval_C, sub_eq_zero]
    exact hw_ne
  have hU_open : IsOpen (ball (0 : ℂ) (seqRadius c₁ s t) ∩ (A : Set ℂ)ᶜ) :=
    isOpen_ball.inter (A.finite_toSet.isClosed.isOpen_compl)
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hU_open w ⟨hw_ball, hw_not_A⟩
  let S : Set ℂ := {z : ℂ | iteratedDeriv j (limitFun c₁ s) z = algEnum i} ∪
    ⋃ n ≥ l, {z : ℂ | (derivative^[j] (seqPoly c₁ s n)).eval z = algEnum i}
  have hS_cnt : S.Countable := by
    refine (countable_preimage_iteratedDeriv_limitFun c₁ s j (algEnum i)).union ?_
    refine Set.countable_iUnion fun n ↦ Set.countable_iUnion fun hn ↦ ?_
    have hndeg : j < (seqPoly c₁ s n).natDegree := by
      have := seqPoly_natDegree_ge c₁ s (n := n) (by omega)
      omega
    have hne_n := derivative_iterate_sub_C_ne_zero hndeg (algEnum i)
    have hsub_fin : {z : ℂ | (derivative^[j] (seqPoly c₁ s n)).eval z = algEnum i} ⊆
        ((derivative^[j] (seqPoly c₁ s n) - C (algEnum i)).roots.toFinset : Set ℂ) := by
      intro z hz
      simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne_n, IsRoot.def,
        eval_sub, eval_C, sub_eq_zero]
      exact hz
    exact ((derivative^[j] (seqPoly c₁ s n) - C (algEnum i)).roots.toFinset.countable_toSet.mono
      hsub_fin)
  obtain ⟨β, hβ_pos, hβ_lt, hdisj⟩ := exists_radius_avoiding_countable hS_cnt w hδ
  have hball_w : ball w β ⊆ ball (0 : ℂ) (seqRadius c₁ s t) ∩ (A : Set ℂ)ᶜ :=
    (Metric.ball_subset_ball hβ_lt.le).trans hball_sub
  let F : ℕ → ℂ → ℂ := fun n z ↦ (derivative^[j] (seqPoly c₁ s n)).eval z - algEnum i
  let f : ℂ → ℂ := fun z ↦ iteratedDeriv j (limitFun c₁ s) z - algEnum i
  have hF_an : ∀ n : ℕ, AnalyticOnNhd ℂ (F n) univ := fun n ↦
    (AnalyticOnNhd.eval_polynomial _).sub analyticOnNhd_const
  have hconv : ∀ K ⊆ (univ : Set ℂ), IsCompact K → TendstoUniformlyOn F f atTop K := by
    intro K _ hK
    have hloc := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp
      (limitFun_iteratedDeriv_tendstoLocallyUniformlyOn c₁ s j) K (subset_univ _) hK
    rw [Metric.tendstoUniformlyOn_iff] at hloc ⊢
    intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hloc ε hε)
    rw [eventually_atTop]
    refine ⟨M, fun n hn z hz ↦ ?_⟩
    have h := hM n hn z hz
    simpa only [F, f, dist_sub_right] using h
  have hsph_ne : ∀ z ∈ sphere w β, f z ≠ 0 := by
    intro z hz h0
    have hzS : z ∈ S := Or.inl (sub_eq_zero.mp h0)
    exact Set.disjoint_left.mp hdisj hzS hz
  obtain ⟨N, hN⟩ := hurwitz_ball isOpen_univ hF_an hconv (subset_univ _) hsph_ne
  set n := max N l
  have hcount_eq := hN n (le_max_left N l)
  have hcount_zero : (∑ᶠ z ∈ ball w β, analyticOrderNatAt (F n) z) = 0 := by
    refine finsum_mem_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    have hz_no : F n z ≠ 0 := by
      intro h0
      have hz_ball : z ∈ ball (0 : ℂ) (seqRadius c₁ s t) := (hball_w hz).1
      have hpre := seqPoly_preimage_ball_eq_of_le c₁ s (t := t) (i := i) (j := j) (n := n)
        ht2 (by omega) (le_max_right N l)
      have hzin : z ∈ {u ∈ ball (0 : ℂ) (seqRadius c₁ s t) |
          (derivative^[j] (seqPoly c₁ s n)).eval u = algEnum i} :=
        ⟨hz_ball, sub_eq_zero.mp h0⟩
      rw [hpre] at hzin
      have hzA : z ∈ (A : Set ℂ) := by
        simp only [A, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp_ne, IsRoot.def,
          eval_sub, eval_C, sub_eq_zero]
        exact hzin.2
      exact (hball_w hz).2 hzA
    have hf_an_z : AnalyticAt ℂ (F n) z := hF_an n z (mem_univ z)
    simp only [analyticOrderNatAt, hf_an_z.analyticOrderAt_eq_zero.2 hz_no, ENat.toNat_zero]
  have hf_an_univ : AnalyticOnNhd ℂ f univ :=
    (limitFun_iteratedDeriv_analyticOnNhd c₁ s j).sub analyticOnNhd_const
  obtain ⟨z₀, hz₀⟩ := iteratedDeriv_limitFun_sub_const_ne_zero c₁ s j (algEnum i)
  have hf_ord_pos : 0 < analyticOrderNatAt f w := by
    have hfw : f w = 0 := sub_eq_zero.mpr hi_eq.symm
    have hf_ne_top : analyticOrderAt f w ≠ ⊤ := by
      rw [ne_eq, analyticOrderAt_eq_top]
      intro hev
      exact hz₀ (hf_an_univ.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ w) hev (mem_univ z₀))
    have hf_ne_zero : analyticOrderAt f w ≠ 0 := by
      rw [ne_eq, (hf_an_univ w (mem_univ w)).analyticOrderAt_eq_zero]
      exact not_not.mpr hfw
    rcases ENat.ne_top_iff_exists.mp hf_ne_top with ⟨m, hm⟩
    simp only [analyticOrderNatAt, ← hm, ENat.toNat_natCast]
    have hm0 : m ≠ 0 := by
      intro hm0
      apply hf_ne_zero
      rw [← hm, hm0, Nat.cast_zero]
    exact Nat.pos_of_ne_zero hm0
  have hsupp_fin : (ball w β ∩ Function.support (fun z ↦ analyticOrderNatAt f z)).Finite := by
    refine (AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact hf_an_univ
      isPreconnected_univ (mem_univ z₀) hz₀ (isCompact_closedBall w β) (subset_univ _)).subset ?_
    rintro z ⟨hzb, hzs⟩
    refine ⟨ball_subset_closedBall hzb, ?_⟩
    by_contra hne
    have hord0 : analyticOrderAt f z = 0 :=
      (hf_an_univ z (mem_univ z)).analyticOrderAt_eq_zero.2 hne
    exact hzs (by simp only [analyticOrderNatAt, hord0, ENat.toNat_zero])
  have hsum_pos : 0 < ∑ᶠ z ∈ ball w β, analyticOrderNatAt f z := by
    rw [finsum_mem_eq_sum_of_subset _ (fun _ hz ↦ hsupp_fin.mem_toFinset.mpr hz)
      (fun _ hz ↦ (hsupp_fin.mem_toFinset.mp hz).1)]
    refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨w, hsupp_fin.mem_toFinset.mpr ⟨mem_ball_self hβ_pos, hf_ord_pos.ne'⟩, hf_ord_pos⟩
  omega

/-! ### Stäckel's Local Inverse Neighborhood (`c₁ = -1`) -/

/-- For `c₁ = -1`, `f := limitFun (-1) s` admits an open ball `Ω = Metric.ball 0 ρ` (`ρ > 0`) on
which `f` is transcendental over `ℂ(z)`, has rational Taylor series `-z + ∑_{h=2}^∞ f_h z^h`,
admits a holomorphic inverse `g` on `Ω` (`f (g z) = z` and `g (f z) = z`), and both `f^(k)` and
`g^(k)` preserve `algebraicComplex` on `Ω` for all `k : ℕ`. -/
theorem exists_stackel_local_inverse (s : ℕ → Bool) :
    ∃ (Ω : Set ℂ) (f g : ℂ → ℂ),
      IsOpen Ω ∧ IsPreconnected Ω ∧ (0 : ℂ) ∈ Ω ∧
      IsTranscendentalOn Ω f ∧ HasRationalCoeffs f ∧
      f 0 = 0 ∧ deriv f 0 = -1 ∧
      AnalyticOnNhd ℂ g Ω ∧
      (∀ z ∈ Ω, f (g z) = z) ∧ (∀ z ∈ Ω, g (f z) = z) ∧
      (∀ z ∈ Ω, z ∈ algebraicComplex → ∀ k : ℕ,
        iteratedDeriv k f z ∈ algebraicComplex ∧ iteratedDeriv k g z ∈ algebraicComplex) := by
  let f : ℂ → ℂ := limitFun (-1) s
  have hf_diff : Differentiable ℂ f := limitFun_differentiable (-1) s
  have hf_trans : Complex.IsTranscendentalEntire f := limitFun_isTranscendentalEntire (-1) s
  have hf_rat : HasRationalCoeffs f := limitFun_hasRationalCoeffs (-1) s
  have hf0 : f 0 = 0 := limitFun_zero (-1) s
  have hf_d0 : deriv f 0 = -1 := by
    rw [show f = limitFun (-1) s from rfl, limitFun_deriv_zero]
    norm_num
  have hd0_ne : deriv f 0 ≠ 0 := by
    rw [hf_d0]
    norm_num
  obtain ⟨V, hV_nhds, hV_inj⟩ :=
    (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (hf_diff.analyticAt 0)).mpr hd0_ne
  have hcont_d : Continuous (deriv f) :=
    continuousOn_univ.mp (hf_diff.differentiableOn.analyticOnNhd isOpen_univ).deriv.continuousOn
  have hd_nhds : {z : ℂ | deriv f z ≠ 0} ∈ 𝓝 (0 : ℂ) :=
    hcont_d.continuousAt.eventually_ne hd0_ne
  obtain ⟨δ, hδ, hU_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp (inter_mem hV_nhds hd_nhds)
  let U : Set ℂ := ball (0 : ℂ) δ
  have hU_open : IsOpen U := isOpen_ball
  have hU_inj : InjOn f U := hV_inj.mono (hU_sub.trans inter_subset_left)
  have hU_deriv : ∀ z ∈ U, deriv f z ≠ 0 := fun z hz ↦ (hU_sub hz).2
  have hfU_diff : DifferentiableOn ℂ f U := hf_diff.differentiableOn
  have himg_open : IsOpen (f '' U) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn hU_open hfU_diff hU_inj
  have h0_img : (0 : ℂ) ∈ f '' U := ⟨0, mem_ball_self hδ, hf0⟩
  have hΩ_nhds : U ∩ f '' U ∈ 𝓝 (0 : ℂ) :=
    (hU_open.inter himg_open).mem_nhds ⟨mem_ball_self hδ, h0_img⟩
  obtain ⟨ρ, hρ, hΩ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hΩ_nhds
  let Ω : Set ℂ := ball (0 : ℂ) ρ
  let g : ℂ → ℂ := Function.invFunOn f U
  refine ⟨Ω, f, g, isOpen_ball, (convex_ball (0 : ℂ) ρ).isPreconnected,
    mem_ball_self hρ,
    isTranscendentalOn_of_isTranscendentalEntire_open hf_trans isOpen_ball
      ⟨0, mem_ball_self hρ⟩,
    hf_rat, hf0, hf_d0, ?_, ?_, ?_, ?_⟩
  · exact ((DifferentiableOn.invFunOn hfU_diff hU_open hU_inj).analyticOnNhd himg_open).mono
      (hΩ_sub.trans inter_subset_right)
  · intro z hz
    exact Function.invFunOn_eq (hΩ_sub hz).2
  · intro z hz
    exact hU_inj.leftInvOn_invFunOn (hΩ_sub hz).1
  · intro z hz hz_alg k
    refine ⟨iteratedDeriv_limitFun_mem_algebraicComplex (-1) s k hz_alg, ?_⟩
    have hz_img : z ∈ f '' U := (hΩ_sub hz).2
    have hgz_alg : g z ∈ algebraicComplex := by
      have hfgz : f (g z) ∈ algebraicComplex := by
        rwa [Function.invFunOn_eq hz_img]
      have hpre := iteratedDeriv_limitFun_preimage_eq (-1) s 0
      rw [iteratedDeriv_zero] at hpre
      exact hpre ▸ hfgz
    exact iteratedDeriv_invFunOn_mem_algebraicComplex hfU_diff hU_open hU_inj hU_deriv
      (fun u _ j hu ↦ iteratedDeriv_limitFun_mem_algebraicComplex (-1) s j hu)
      hz_img hgz_alg k

end Papers.arxiv_2401_01907
