module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, "Asymptotic expansions for the
   reciprocal Hardy-Littlewood logarithmic integrals", arXiv:2412.19866,
   https://arxiv.org/abs/2412.19866. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.Chebyshev
public import PaperLib.Analysis.Asymptotics.AsymptoticExpansion
public import Papers.arxiv_2412_19866.Integrals
public import Papers.arxiv_2412_19866.MainTheorem
public import Papers.arxiv_2412_19866.Sequence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.LSeries.Basic
import Papers.arxiv_2412_19866.FourierPNT
import Papers.arxiv_2412_19866.SmoothProfile
import Papers.arxiv_2412_19866.ZetaBounds

/-!
# Unconditional Proof of Panaitopol's Asymptotic Expansion (Proposition 1.2)

This module gives an unconditional proof of **Proposition 1.2** (`panaitopol`, `main.tex:154-160`)
of Glenn Bruda, *"Asymptotic expansions for the reciprocal Hardy-Littlewood logarithmic integrals"*
(`arXiv:2412.19866`), using only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- `psi_sub_id_isBigO_div_log_pow`: the super-logarithmic Prime Number Theorem error bound
  $\psi(x) - x = O(x / (\log x)^M)$ for every $M \in \mathbb{N}$, proved by combining the
  polylogarithmic derivative bounds for the regularized log-derivative of $\zeta(s)$ on
  $\mathrm{Re}(s) = 1$ (`Papers.arxiv_2412_19866.ZetaBounds`), the quantitative Fourier
  identity and $K$-fold integration by parts (`Papers.arxiv_2412_19866.FourierPNT`), and the
  bandlimited smooth profile estimates (`Papers.arxiv_2412_19866.SmoothProfile`).
- `theta_sub_id_isBigO_div_log_pow`: transfer to Chebyshev's $\theta(x) - x = O(x / (\log x)^M)$.
- `primeCounting_sub_logIntegral_isBigO_div_log_pow`: Abel summation transfer to
  $\pi(x) - \mathrm{li}(x) = O(x / (\log x)^M)$ for every $M \in \mathbb{N}$.
- `panaitopol_asymptotic_expansion`, `panaitopol_asymptotic_expansion_nat`, and
  `panaitopol_asymptotic_expansion_indecomposable`: **Proposition 1.2** (`main.tex:154-160`),
  $$\frac{1}{\pi(x)} \sim \frac{\log x}{x}
    \left(1 - \frac{1}{\log x} - \sum_{n \ge 2} \frac{\mathcal{I}_n}{(\log x)^n}\right)$$
  as $x \to +\infty$, deduced via `hasAsymptoticExpansion_inv_of_sub_isBigO_all` from the $k = 1$
  case of Theorem 2.7 (`inv_logIntegral_hasAsymptoticExpansion`).
-/

public section

open Complex hiding log
open Real MeasureTheory Filter Set FourierTransform Asymptotics SchwartzMap

namespace Papers.arxiv_2412_19866

/-! ### Part 1: Super-Logarithmic Prime Number Theorem for `Chebyshev.psi` -/

private lemma integral_profileReal_sub_one_le {δ z : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hz : 1 ≤ z) :
    |(∫ u in Ici (-Real.log z), profileReal δ (Real.log z + 1) u) - 1| ≤ z⁻¹ + 3 * δ := by
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hlogz_nn : 0 ≤ Real.log z := Real.log_nonneg hz
  set R : ℝ := Real.log z + 1
  have hint_all : Integrable (profileReal δ R) :=
    (contDiff_profileReal δ R).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_profileReal hδ R)
  have hsplit :
      ∫ u in Ici (-Real.log z), profileReal δ R u =
        (∫ u in (-Real.log z)..(0 : ℝ), profileReal δ R u) +
          ∫ u in (0 : ℝ)..δ, profileReal δ R u := by
    have hIcc : ∫ u in Ici (-Real.log z), profileReal δ R u =
        ∫ u in Ioc (-Real.log z) δ, profileReal δ R u := by
      rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm]
      have hsub : Ioc (-Real.log z) δ ⊆ Ioi (-Real.log z) := Ioc_subset_Ioi_self
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      by_cases h1 : u ∈ Ioc (-Real.log z) δ
      · simp [Set.indicator_of_mem h1, Set.indicator_of_mem (hsub h1)]
      · by_cases h2 : u ∈ Ioi (-Real.log z)
        · have hge : δ ≤ u := by
            by_contra hlt
            exact h1 ⟨h2, (lt_of_not_ge hlt).le⟩
          simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
            profileReal_eq_zero_of_ge hδ hge]
        · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [hIcc, ← intervalIntegral.integral_of_le (by linarith : -Real.log z ≤ δ)]
    exact (intervalIntegral.integral_add_adjacent_intervals
      hint_all.intervalIntegrable hint_all.intervalIntegrable).symm
  have hleft : ∫ u in (-Real.log z)..(0 : ℝ), profileReal δ R u = 1 - z⁻¹ := by
    have hcongr : ∫ u in (-Real.log z)..(0 : ℝ), profileReal δ R u =
        ∫ u in (-Real.log z)..(0 : ℝ), Real.exp u := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le (by linarith : -Real.log z ≤ 0)] at hu
      rw [profileReal_eq, cutoffL_eq_one_of_nonneg (by dsimp only [R]; linarith [hu.1]),
        cutoffR_eq_one_of_nonpos (div_nonpos_of_nonpos_of_nonneg hu.2 hδ.le), mul_one, mul_one]
    rw [hcongr, integral_exp, Real.exp_zero, Real.exp_neg, Real.exp_log hz_pos]
  have hright_nn : 0 ≤ ∫ u in (0 : ℝ)..δ, profileReal δ R u :=
    intervalIntegral.integral_nonneg hδ.le fun u _ ↦ profileReal_nonneg δ R u
  have hright_le : ∫ u in (0 : ℝ)..δ, profileReal δ R u ≤ 3 * δ := by
    calc ∫ u in (0 : ℝ)..δ, profileReal δ R u
        ≤ ∫ _ in (0 : ℝ)..δ, (3 : ℝ) := by
          refine intervalIntegral.integral_mono_on hδ.le
            hint_all.intervalIntegrable intervalIntegrable_const fun u hu ↦ ?_
          calc profileReal δ R u ≤ Real.exp u := profileReal_le_exp δ R u
            _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (hu.2.trans hδ1)
            _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
      _ = 3 * δ := by simp [mul_comm]
  have hinv_nn : 0 ≤ z⁻¹ := inv_nonneg.mpr hz_pos.le
  rw [hsplit, hleft, abs_le]
  constructor <;> linarith

private lemma vonMangoldt_profileReal_tsum_eq {δ z : ℝ} (hδ : 0 < δ) (hz : 1 ≤ z) :
    (∑' n : ℕ, LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) 1 n *
        (profileReal δ (Real.log z + 1) (Real.log (n / z)) : ℂ)) =
      (((∑ n ∈ Finset.Ioc 0 ⌊Real.exp δ * z⌋₊,
          ArithmeticFunction.vonMangoldt n * cutoffR (Real.log (n / z) / δ)) / z : ℝ) : ℂ) := by
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  set N : ℕ := ⌊Real.exp δ * z⌋₊
  have hzero : ∀ n : ℕ, n ∉ Finset.Ioc 0 N →
      LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) 1 n *
        (profileReal δ (Real.log z + 1) (Real.log (n / z)) : ℂ) = 0 := by
    intro n hn
    rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
    rcases hn with h0 | hgt
    · rw [Nat.le_zero.mp h0]; simp [LSeries.term]
    · have hreal : Real.exp δ * z < (n : ℝ) := by
        have h1 : Real.exp δ * z < (N : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp δ * z)
        have h2 : (N + 1 : ℕ) ≤ n := hgt
        have h3 : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h2
        linarith
      have hdiv : Real.exp δ < (n : ℝ) / z := (lt_div_iff₀ hz_pos).mpr hreal
      have hlog : δ < Real.log ((n : ℝ) / z) := by
        rw [← Real.log_exp δ]
        exact Real.log_lt_log (Real.exp_pos δ) hdiv
      rw [profileReal_eq_zero_of_ge hδ hlog.le, Complex.ofReal_zero, mul_zero]
  rw [tsum_eq_sum hzero, Complex.ofReal_div, Complex.ofReal_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_pos : 0 < n := (Finset.mem_Ioc.mp hn).1
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
  have hcutL : cutoffL (Real.log ((n : ℝ) / z) + (Real.log z + 1)) = 1 := by
    rw [Real.log_div hn_real.ne' hz_pos.ne']
    exact cutoffL_eq_one_of_nonneg (by linarith [Real.log_nonneg h1])
  have hprof : profileReal δ (Real.log z + 1) (Real.log ((n : ℝ) / z)) =
      ((n : ℝ) / z) * cutoffR (Real.log ((n : ℝ) / z) / δ) := by
    rw [profileReal_eq, hcutL, mul_one, Real.exp_log (div_pos hn_real hz_pos)]
  rw [LSeries.term_of_ne_zero hn_ne, cpow_one, hprof]
  push_cast
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
  field_simp [hnC, Complex.ofReal_ne_zero.mpr hz_pos.ne']

private lemma smoothSum_bounds_psi {δ z : ℝ} (hδ : 0 < δ) (hz : 1 ≤ z) :
    Chebyshev.psi z / z ≤
      (∑ n ∈ Finset.Ioc 0 ⌊Real.exp δ * z⌋₊,
        ArithmeticFunction.vonMangoldt n * cutoffR (Real.log (n / z) / δ)) / z ∧
    (∑ n ∈ Finset.Ioc 0 ⌊Real.exp δ * z⌋₊,
      ArithmeticFunction.vonMangoldt n * cutoffR (Real.log (n / z) / δ)) / z ≤
      Chebyshev.psi (Real.exp δ * z) / z := by
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  constructor
  · refine div_le_div_of_nonneg_right ?_ hz_pos.le
    have hsub : Finset.Ioc 0 ⌊z⌋₊ ⊆ Finset.Ioc 0 ⌊Real.exp δ * z⌋₊ := by
      refine Finset.Ioc_subset_Ioc_right (Nat.floor_mono ?_)
      have h1 : 1 ≤ Real.exp δ := Real.one_le_exp hδ.le
      nlinarith
    unfold Chebyshev.psi
    calc ∑ n ∈ Finset.Ioc 0 ⌊z⌋₊, ArithmeticFunction.vonMangoldt n
        = ∑ n ∈ Finset.Ioc 0 ⌊z⌋₊,
            ArithmeticFunction.vonMangoldt n * cutoffR (Real.log (n / z) / δ) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hle : (n : ℝ) ≤ z := (Nat.le_floor_iff hz_pos.le).mp (Finset.mem_Ioc.mp hn).2
          have hdiv : (n : ℝ) / z ≤ 1 := (div_le_one hz_pos).mpr hle
          have hlog : Real.log ((n : ℝ) / z) ≤ 0 := Real.log_nonpos (by positivity) hdiv
          rw [cutoffR_eq_one_of_nonpos (div_nonpos_of_nonpos_of_nonneg hlog hδ.le), mul_one]
      _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊Real.exp δ * z⌋₊,
            ArithmeticFunction.vonMangoldt n * cutoffR (Real.log (n / z) / δ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦
            mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (cutoffR_nonneg _)
  · refine div_le_div_of_nonneg_right ?_ hz_pos.le
    unfold Chebyshev.psi
    refine Finset.sum_le_sum fun n _ ↦ ?_
    calc ArithmeticFunction.vonMangoldt n * cutoffR (Real.log (n / z) / δ)
        ≤ ArithmeticFunction.vonMangoldt n * 1 :=
          mul_le_mul_of_nonneg_left (cutoffR_le_one _) ArithmeticFunction.vonMangoldt_nonneg
      _ = ArithmeticFunction.vonMangoldt n := mul_one _

private lemma log_pow_le_const_mul_self (d p : ℕ) :
    ∃ C > 0, ∀ {L : ℝ}, 1 ≤ L → (Real.log (2 * L ^ d + 3)) ^ p ≤ C * L := by
  set ε : ℝ := ((p + 1 : ℕ) : ℝ)⁻¹
  have hε : 0 < ε := by positivity
  set A : ℝ := Real.log 5 + (d : ℝ) * (p + 1 : ℕ)
  have hA_pos : 0 < A := by
    have h1 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    positivity
  refine ⟨A ^ p, by positivity, fun {L} hL ↦ ?_⟩
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hlogL : Real.log L ≤ (p + 1 : ℕ) * L ^ ε := by
    have h1 : ε * Real.log L = Real.log (L ^ ε) := (Real.log_rpow hL_pos ε).symm
    have h2 : Real.log (L ^ ε) ≤ L ^ ε - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos ε)
    have h3 : ε * Real.log L ≤ L ^ ε := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (p + 1 : ℕ))
    have hcancel : ((p + 1 : ℕ) : ℝ) * (ε * Real.log L) = Real.log L := by
      dsimp only [ε]; field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)]
    linarith
  have h5 : 2 * L ^ d + 3 ≤ 5 * L ^ d := by
    have h1 : (1 : ℝ) ≤ L ^ d := one_le_pow₀ hL
    linarith
  have hlog_bd : Real.log (2 * L ^ d + 3) ≤ A * L ^ ε := by
    have h1 : Real.log (2 * L ^ d + 3) ≤ Real.log (5 * L ^ d) :=
      Real.log_le_log (by positivity) h5
    have h2 : Real.log (5 * L ^ d) = Real.log 5 + (d : ℝ) * Real.log L := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero d hL_pos.ne'), Real.log_pow]
    have hLε : 1 ≤ L ^ ε := Real.one_le_rpow hL hε.le
    have hlog5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    calc Real.log (2 * L ^ d + 3)
        ≤ Real.log 5 + (d : ℝ) * Real.log L := h2 ▸ h1
      _ ≤ Real.log 5 * L ^ ε + (d : ℝ) * ((p + 1 : ℕ) * L ^ ε) := by
          gcongr
          exact le_mul_of_one_le_right hlog5_nn hLε
      _ = A * L ^ ε := by dsimp only [A]; ring
  have hlog_nn : 0 ≤ Real.log (2 * L ^ d + 3) :=
    Real.log_nonneg (by nlinarith [one_le_pow₀ (n := d) hL])
  calc (Real.log (2 * L ^ d + 3)) ^ p
      ≤ (A * L ^ ε) ^ p := pow_le_pow_left₀ hlog_nn hlog_bd p
    _ = A ^ p * (L ^ ε) ^ p := mul_pow _ _ _
    _ = A ^ p * L ^ ((p : ℝ) * ε) := by
        rw [← Real.rpow_natCast (L ^ ε) p, ← Real.rpow_mul hL_pos.le]
        congr 2; ring
    _ ≤ A ^ p * L ^ (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL ?_) (by positivity)
        dsimp only [ε]
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        push_cast; linarith
    _ = A ^ p * L := by rw [Real.rpow_one]

/-- Core smoothed-sum asymptotic bound for any `M ≥ 1`, `z ≥ exp 2`, and `δ` in the range
`2⁻¹ ^ M * (log z)⁻¹ ^ M ≤ δ ≤ (log z)⁻¹ ^ M`. -/
private lemma exists_smoothSum_sub_one_bound {M : ℕ} (hM : 1 ≤ M) :
    ∃ C_S > 0, ∀ {z δ : ℝ}, Real.exp 2 ≤ z →
      (2 : ℝ)⁻¹ ^ M * (Real.log z)⁻¹ ^ M ≤ δ → δ ≤ (Real.log z)⁻¹ ^ M →
        |(∑ n ∈ Finset.Ioc 0 ⌊Real.exp δ * z⌋₊,
          ArithmeticFunction.vonMangoldt n * cutoffR (Real.log (n / z) / δ)) / z - 1| ≤
          C_S / (Real.log z) ^ M := by
  obtain ⟨K_CL, hK_CL, hCL⟩ := exists_chebyshev_lorentz_const
  obtain ⟨C_E, hC_E, hE⟩ := exists_errSchwartz_lorentz_bound
  set K : ℕ := 3 * M + 1
  obtain ⟨C_K, hC_K, hCont⟩ := exists_contour_integral_bound K
  obtain ⟨C_log, hC_log, hlog_bd⟩ := log_pow_le_const_mul_self (2 * M) (9 * K + 9)
  set C_S : ℝ := C_K * C_log + K_CL * C_E * (2 ^ (2 * M) : ℝ) + (M.factorial : ℝ) + 3
  have hC_S : 0 < C_S := by positivity
  refine ⟨C_S, hC_S, fun {z δ} hz hδ_lo hδ_hi ↦ ?_⟩
  have hz_gt1 : 1 < z := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hz
  have hz_ge1 : 1 ≤ z := hz_gt1.le
  have hz_pos : 0 < z := lt_trans zero_lt_one hz_gt1
  set L : ℝ := Real.log z
  have hL_ge2 : 2 ≤ L := by
    dsimp only [L]
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos 2) hz
  have hL_ge1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hδ1 : δ ≤ 1 := hδ_hi.trans (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL_ge1))
  set R : ℝ := L + 1
  set T : ℝ := L ^ (2 * M)
  have hT_ge1 : 1 ≤ T := one_le_pow₀ hL_ge1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge1
  set S_val : ℝ := (∑ n ∈ Finset.Ioc 0 ⌊Real.exp δ * z⌋₊,
    ArithmeticFunction.vonMangoldt n * cutoffR (Real.log (n / z) / δ)) / z
  set I_val : ℝ := ∫ u in Ici (-L), profileReal δ R u
  have hphi_eq : phiSchwartz hδ_pos R =
      psiTrunc hδ_pos R hT_pos + errSchwartz hδ_pos R hT_pos :=
    phiSchwartz_eq_psiTrunc_add_errSchwartz hδ_pos R hT_pos
  have hdiff_eq :
      ((S_val - I_val : ℝ) : ℂ) =
        (∫ t : ℝ, zetaLogDerivReg (1 + (t : ℂ) * I) * psiTrunc hδ_pos R hT_pos t *
            (z : ℂ) ^ ((t : ℂ) * I)) +
          ((∑' n : ℕ, LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) 1 n *
              (𝓕 (errSchwartz hδ_pos R hT_pos)) (fourierScale * Real.log (n / z))) -
            ∫ u in Ici (-L), (𝓕 (errSchwartz hδ_pos R hT_pos)) (fourierScale * u)) := by
    have hS_eq :
        ((S_val : ℝ) : ℂ) =
          ∑' n : ℕ, LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) 1 n *
            (𝓕 (phiSchwartz hδ_pos R)) (fourierScale * Real.log (n / z)) := by
      symm
      refine (tsum_congr fun n ↦ ?_).trans (vonMangoldt_profileReal_tsum_eq hδ_pos hz_ge1)
      rw [fourier_phiSchwartz_apply hδ_pos R]
    have hI_eq :
        ((I_val : ℝ) : ℂ) =
          ∫ u in Ici (-L), (𝓕 (phiSchwartz hδ_pos R)) (fourierScale * u) := by
      dsimp only [I_val]
      have hint_on : IntegrableOn (profileReal δ R) (Ici (-L)) :=
        ((contDiff_profileReal δ R).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_profileReal hδ_pos R)).integrableOn
      have hcomm : ((∫ u in Ici (-L), profileReal δ R u : ℝ) : ℂ) =
          ∫ u in Ici (-L), (profileReal δ R u : ℂ) :=
        (Complex.ofRealCLM.integral_comp_comm hint_on).symm
      rw [hcomm]
      refine setIntegral_congr_fun measurableSet_Ici fun u _ ↦ ?_
      exact (fourier_phiSchwartz_apply hδ_pos R u).symm
    have hS_split :
        (∑' n : ℕ, LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) 1 n *
            (𝓕 (phiSchwartz hδ_pos R)) (fourierScale * Real.log (n / z))) =
          (∑' n : ℕ, LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) 1 n *
            (𝓕 (psiTrunc hδ_pos R hT_pos)) (fourierScale * Real.log (n / z))) +
          (∑' n : ℕ, LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) 1 n *
            (𝓕 (errSchwartz hδ_pos R hT_pos)) (fourierScale * Real.log (n / z))) := by
      rw [← (summable_vonMangoldt_mul_fourier (psiTrunc hδ_pos R hT_pos) hz_ge1).tsum_add
        (summable_vonMangoldt_mul_fourier (errSchwartz hδ_pos R hT_pos) hz_ge1)]
      refine tsum_congr fun n ↦ ?_
      rw [hphi_eq, FourierAdd.fourier_add, add_apply, mul_add]
    have hint_f (f : 𝓢(ℝ, ℂ)) :
        IntegrableOn (fun u : ℝ ↦ (𝓕 f) (fourierScale * u)) (Ici (-L)) := by
      have hsc : fourierScale ≠ 0 := by change Real.pi⁻¹ * 2⁻¹ ≠ 0; positivity
      exact ((𝓕 f).integrable.comp_mul_left' hsc).integrableOn
    have hI_split :
        ∫ u in Ici (-L), (𝓕 (phiSchwartz hδ_pos R)) (fourierScale * u) =
          (∫ u in Ici (-L), (𝓕 (psiTrunc hδ_pos R hT_pos)) (fourierScale * u)) +
            ∫ u in Ici (-L), (𝓕 (errSchwartz hδ_pos R hT_pos)) (fourierScale * u) := by
      rw [← integral_add (hint_f (psiTrunc hδ_pos R hT_pos))
        (hint_f (errSchwartz hδ_pos R hT_pos))]
      refine setIntegral_congr_fun measurableSet_Ici fun u _ ↦ ?_
      rw [hphi_eq, FourierAdd.fourier_add, add_apply]
    have hfid := vonMangoldt_fourier_identity
      (hasCompactSupport_psiTrunc hδ_pos R hT_pos) hz_ge1
    rw [Complex.ofReal_sub, hS_eq, hI_eq, hS_split, hI_split, ← hfid]
    ring
  have hterm1 :
      ‖∫ t : ℝ, zetaLogDerivReg (1 + (t : ℂ) * I) * psiTrunc hδ_pos R hT_pos t *
          (z : ℂ) ^ ((t : ℂ) * I)‖ ≤
        C_K * C_log / L ^ M := by
    have h1 := hCont hδ_pos hδ1 R hT_ge1 hz_gt1
    calc ‖∫ t : ℝ, zetaLogDerivReg (1 + (t : ℂ) * I) * psiTrunc hδ_pos R hT_pos t *
            (z : ℂ) ^ ((t : ℂ) * I)‖
        ≤ C_K * T * (Real.log (2 * T + 3)) ^ (9 * K + 9) / L ^ K := h1
      _ ≤ C_K * T * (C_log * L) / L ^ K := by
          gcongr
          exact hlog_bd hL_ge1
      _ = C_K * C_log / L ^ M := by
          dsimp only [T, K]
          have hpow : L ^ (3 * M + 1) = L ^ (2 * M) * L * L ^ M := by
            rw [← pow_succ, ← pow_add]; congr 1; omega
          rw [hpow]
          field_simp [hL_pos.ne']
  have hterm2 :
      ‖(∑' n : ℕ, LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) 1 n *
          (𝓕 (errSchwartz hδ_pos R hT_pos)) (fourierScale * Real.log (n / z))) -
        ∫ u in Ici (-L), (𝓕 (errSchwartz hδ_pos R hT_pos)) (fourierScale * u)‖ ≤
        K_CL * C_E * (2 ^ (2 * M) : ℝ) / L ^ M := by
    have hcl := hCL (errSchwartz hδ_pos R hT_pos) (by positivity) (hE hδ_pos hδ1 R hT_ge1) hz_ge1
    have h1 : (1 : ℝ) ≤ 2 ^ M * L ^ M * δ := by
      have hmul := mul_le_mul_of_nonneg_left hδ_lo (by positivity : (0 : ℝ) ≤ 2 ^ M * L ^ M)
      have hcancel : (2 : ℝ) ^ M * L ^ M * ((2 : ℝ)⁻¹ ^ M * L⁻¹ ^ M) = 1 := by
        rw [inv_pow, inv_pow]; field_simp [hL_pos.ne']
      linarith
    have h1sq : (1 : ℝ) ≤ (2 ^ M * L ^ M * δ) ^ 2 := by nlinarith
    have hdenom : L ^ M ≤ (2 ^ (2 * M) : ℝ) * (δ ^ 2 * T ^ 2) := by
      have hLM : L ^ M ≤ L ^ (2 * M) := pow_le_pow_right₀ hL_ge1 (by omega)
      have hmul := mul_le_mul_of_nonneg_left h1sq (by positivity : (0 : ℝ) ≤ L ^ (2 * M))
      have heq : L ^ (2 * M) * (2 ^ M * L ^ M * δ) ^ 2 =
          (2 ^ (2 * M) : ℝ) * (δ ^ 2 * T ^ 2) := by
        dsimp only [T]
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, show M * 2 = 2 * M by omega]
        have h4 : L ^ (2 * M) * L ^ (2 * M) = L ^ (2 * M * 2) := by
          rw [← pow_add]; congr 1; omega
        calc L ^ (2 * M) * (2 ^ (2 * M) * L ^ (2 * M) * δ ^ 2)
            = 2 ^ (2 * M) * (δ ^ 2 * (L ^ (2 * M) * L ^ (2 * M))) := by ring
          _ = (2 ^ (2 * M) : ℝ) * (δ ^ 2 * L ^ (2 * M * 2)) := by rw [h4]
      linarith
    have hfrac : C_E / (δ ^ 2 * T ^ 2) ≤ C_E * (2 ^ (2 * M) : ℝ) / L ^ M := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc C_E * L ^ M
          ≤ C_E * ((2 ^ (2 * M) : ℝ) * (δ ^ 2 * T ^ 2)) :=
            mul_le_mul_of_nonneg_left hdenom hC_E.le
        _ = C_E * (2 ^ (2 * M) : ℝ) * (δ ^ 2 * T ^ 2) := by ring
    calc ‖(∑' n : ℕ, LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) 1 n *
            (𝓕 (errSchwartz hδ_pos R hT_pos)) (fourierScale * Real.log (n / z))) -
          ∫ u in Ici (-L), (𝓕 (errSchwartz hδ_pos R hT_pos)) (fourierScale * u)‖
        ≤ K_CL * (C_E / (δ ^ 2 * T ^ 2)) := hcl
      _ ≤ K_CL * (C_E * (2 ^ (2 * M) : ℝ) / L ^ M) := mul_le_mul_of_nonneg_left hfrac hK_CL.le
      _ = K_CL * C_E * (2 ^ (2 * M) : ℝ) / L ^ M := by ring
  have hterm3 : |I_val - 1| ≤ ((M.factorial : ℝ) + 3) / L ^ M := by
    have hI := integral_profileReal_sub_one_le hδ_pos hδ1 hz_ge1
    have hinvz : z⁻¹ ≤ (M.factorial : ℝ) / L ^ M := by
      have hexp : L ^ M / (M.factorial : ℝ) ≤ z := by
        calc L ^ M / (M.factorial : ℝ)
            ≤ Real.exp L := Real.pow_div_factorial_le_exp L hL_pos.le M
          _ = z := Real.exp_log hz_pos
      have hfac : (0 : ℝ) < M.factorial := Nat.cast_pos.mpr (Nat.factorial_pos M)
      rw [div_le_iff₀ hfac] at hexp
      rw [inv_eq_one_div, div_le_div_iff₀ hz_pos (by positivity)]
      linarith
    have h3δ : 3 * δ ≤ 3 / L ^ M := by
      have h1 : δ ≤ 1 / L ^ M := by rwa [inv_pow, ← one_div] at hδ_hi
      calc 3 * δ ≤ 3 * (1 / L ^ M) := by linarith
        _ = 3 / L ^ M := by ring
    calc |I_val - 1| ≤ z⁻¹ + 3 * δ := hI
      _ ≤ (M.factorial : ℝ) / L ^ M + 3 / L ^ M := add_le_add hinvz h3δ
      _ = ((M.factorial : ℝ) + 3) / L ^ M := by ring
  have hSI : |S_val - I_val| ≤ (C_K * C_log + K_CL * C_E * (2 ^ (2 * M) : ℝ)) / L ^ M := by
    have hnorm : |S_val - I_val| = ‖((S_val - I_val : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, hdiff_eq]
    calc ‖(∫ t : ℝ, zetaLogDerivReg (1 + (t : ℂ) * I) * psiTrunc hδ_pos R hT_pos t *
              (z : ℂ) ^ ((t : ℂ) * I)) +
            ((∑' n : ℕ, LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) 1 n *
                (𝓕 (errSchwartz hδ_pos R hT_pos)) (fourierScale * Real.log (n / z))) -
              ∫ u in Ici (-L), (𝓕 (errSchwartz hδ_pos R hT_pos)) (fourierScale * u))‖
        ≤ ‖∫ t : ℝ, zetaLogDerivReg (1 + (t : ℂ) * I) * psiTrunc hδ_pos R hT_pos t *
              (z : ℂ) ^ ((t : ℂ) * I)‖ +
          ‖(∑' n : ℕ, LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) 1 n *
              (𝓕 (errSchwartz hδ_pos R hT_pos)) (fourierScale * Real.log (n / z))) -
            ∫ u in Ici (-L), (𝓕 (errSchwartz hδ_pos R hT_pos)) (fourierScale * u)‖ :=
          norm_add_le _ _
      _ ≤ C_K * C_log / L ^ M + K_CL * C_E * (2 ^ (2 * M) : ℝ) / L ^ M :=
          add_le_add hterm1 hterm2
      _ = (C_K * C_log + K_CL * C_E * (2 ^ (2 * M) : ℝ)) / L ^ M := by ring
  calc |S_val - 1|
      = |(S_val - I_val) + (I_val - 1)| := by ring_nf
    _ ≤ |S_val - I_val| + |I_val - 1| := abs_add_le _ _
    _ ≤ (C_K * C_log + K_CL * C_E * (2 ^ (2 * M) : ℝ)) / L ^ M +
          ((M.factorial : ℝ) + 3) / L ^ M := add_le_add hSI hterm3
    _ = C_S / L ^ M := by dsimp only [C_S]; ring

/-- **Super-logarithmic Prime Number Theorem for `Chebyshev.psi`**: for every `M : ℕ`,
$$\psi(x) - x = O\!\left(\frac{x}{(\log x)^M}\right) \qquad (x \to +\infty).$$ -/
theorem psi_sub_id_isBigO_div_log_pow (M : ℕ) :
    (fun x : ℝ ↦ Chebyshev.psi x - x) =O[atTop] (fun x : ℝ ↦ x / (Real.log x) ^ M) := by
  set M' : ℕ := max M 1
  have hM' : 1 ≤ M' := le_max_right M 1
  have hMM' : M ≤ M' := le_max_left M 1
  obtain ⟨C_S, hC_S, hS⟩ := exists_smoothSum_sub_one_bound hM'
  refine IsBigO.of_bound (1 + C_S * (2 ^ M' : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (Real.exp 4)] with x hx
  have hL_ge4 : 4 ≤ Real.log x := by
    rw [← Real.log_exp 4]
    exact Real.log_le_log (Real.exp_pos 4) hx
  set L : ℝ := Real.log x
  have hL_ge1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hx_ge_e2 : Real.exp 2 ≤ x := (Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 4)).trans hx
  have hx_ge1 : 1 ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4)).trans hx
  have hx_pos : 0 < x := by linarith
  set δ : ℝ := L⁻¹ ^ M'
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL_ge1)
  have hupper : Chebyshev.psi x - x ≤ (1 + C_S * (2 ^ M' : ℝ)) * (x / L ^ M') := by
    have hlo : (2 : ℝ)⁻¹ ^ M' * L⁻¹ ^ M' ≤ δ := by
      have h2 : (2 : ℝ)⁻¹ ^ M' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc (2 : ℝ)⁻¹ ^ M' * L⁻¹ ^ M'
          ≤ 1 * L⁻¹ ^ M' := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = δ := one_mul _
    have hbd := hS hx_ge_e2 hlo le_rfl
    have hψ := (smoothSum_bounds_psi hδ_pos hx_ge1).1
    have hdiv : Chebyshev.psi x / x ≤ 1 + C_S / L ^ M' := by
      linarith [(abs_le.mp hbd).2]
    have hmul := (div_le_iff₀ hx_pos).mp hdiv
    have hCS_le : C_S ≤ 1 + C_S * (2 ^ M' : ℝ) := by
      have h1 : (1 : ℝ) ≤ 2 ^ M' := one_le_pow₀ (by norm_num)
      nlinarith
    calc Chebyshev.psi x - x
        ≤ C_S * (x / L ^ M') := by
          linarith [show (1 + C_S / L ^ M') * x = x + C_S * (x / L ^ M') by ring]
      _ ≤ (1 + C_S * (2 ^ M' : ℝ)) * (x / L ^ M') :=
          mul_le_mul_of_nonneg_right hCS_le (by positivity)
  have hlower : -((1 + C_S * (2 ^ M' : ℝ)) * (x / L ^ M')) ≤ Chebyshev.psi x - x := by
    set z₁ : ℝ := Real.exp (-δ) * x
    have hz₁_pos : 0 < z₁ := mul_pos (Real.exp_pos (-δ)) hx_pos
    have hlogz₁ : Real.log z₁ = L - δ := by
      dsimp only [z₁, L]
      rw [Real.log_mul (Real.exp_pos (-δ)).ne' hx_pos.ne', Real.log_exp]
      ring
    have hlogz₁_ge : L / 2 ≤ Real.log z₁ := by rw [hlogz₁]; linarith
    have hlogz₁_ge2 : 2 ≤ Real.log z₁ := by linarith
    have hlogz₁_pos : 0 < Real.log z₁ := by linarith
    have hlogz₁_le : Real.log z₁ ≤ L := by rw [hlogz₁]; linarith
    have hz₁_ge_e2 : Real.exp 2 ≤ z₁ := by
      rw [← Real.exp_log hz₁_pos]
      exact Real.exp_le_exp.mpr hlogz₁_ge2
    have hz₁_ge1 : 1 ≤ z₁ := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans hz₁_ge_e2
    have hlo₁ : (2 : ℝ)⁻¹ ^ M' * (Real.log z₁)⁻¹ ^ M' ≤ δ := by
      have hinv : (2 : ℝ)⁻¹ * (Real.log z₁)⁻¹ ≤ L⁻¹ := by
        rw [← mul_inv, inv_le_inv₀ (by positivity) hL_pos]
        linarith
      calc (2 : ℝ)⁻¹ ^ M' * (Real.log z₁)⁻¹ ^ M'
          = ((2 : ℝ)⁻¹ * (Real.log z₁)⁻¹) ^ M' := (mul_pow _ _ _).symm
        _ ≤ L⁻¹ ^ M' := pow_le_pow_left₀ (by positivity) hinv M'
    have hhi₁ : δ ≤ (Real.log z₁)⁻¹ ^ M' :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ hlogz₁_pos hlogz₁_le) M'
    have hbd₁ := hS hz₁_ge_e2 hlo₁ hhi₁
    have hexp_mul : Real.exp δ * z₁ = x := by
      dsimp only [z₁]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hψ₁ := (smoothSum_bounds_psi hδ_pos hz₁_ge1).2
    rw [hexp_mul] at hbd₁ hψ₁
    have hC_div : C_S / (Real.log z₁) ^ M' ≤ C_S * (2 ^ M' : ℝ) / L ^ M' := by
      have hpow : (L / 2) ^ M' ≤ (Real.log z₁) ^ M' :=
        pow_le_pow_left₀ (by positivity) hlogz₁_ge M'
      rw [div_pow] at hpow
      calc C_S / (Real.log z₁) ^ M'
          ≤ C_S / (L ^ M' / 2 ^ M') :=
            div_le_div_of_nonneg_left hC_S.le (by positivity) hpow
        _ = C_S * (2 ^ M' : ℝ) / L ^ M' := by field_simp [hL_pos.ne']
    have hdiv₁ : 1 - C_S * (2 ^ M' : ℝ) / L ^ M' ≤ Chebyshev.psi x / z₁ := by
      linarith [(abs_le.mp hbd₁).1]
    have hmul₁ := (le_div_iff₀ hz₁_pos).mp hdiv₁
    have hz₁_le_x : z₁ ≤ x := by
      calc z₁ = Real.exp (-δ) * x := rfl
        _ ≤ 1 * x := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith)) hx_pos.le
        _ = x := one_mul x
    have hz₁_ge : (1 - δ) * x ≤ z₁ := by
      have hexp : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
      exact mul_le_mul_of_nonneg_right hexp hx_pos.le
    have hterm_le : (C_S * (2 ^ M' : ℝ) / L ^ M') * z₁ ≤ (C_S * (2 ^ M' : ℝ) / L ^ M') * x :=
      mul_le_mul_of_nonneg_left hz₁_le_x (by positivity)
    have hδ_eq : δ * x = x / L ^ M' := by
      dsimp only [δ]; rw [inv_pow, ← div_eq_inv_mul]
    have hrhs : (1 - δ) * x - (C_S * (2 ^ M' : ℝ) / L ^ M') * x =
        x - (1 + C_S * (2 ^ M' : ℝ)) * (x / L ^ M') := by
      rw [sub_mul, one_mul, hδ_eq]; ring
    linarith [show (1 - C_S * (2 ^ M' : ℝ) / L ^ M') * z₁ =
      z₁ - (C_S * (2 ^ M' : ℝ) / L ^ M') * z₁ by ring]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  calc |Chebyshev.psi x - x|
      ≤ (1 + C_S * (2 ^ M' : ℝ)) * (x / L ^ M') := abs_le.mpr ⟨hlower, hupper⟩
    _ ≤ (1 + C_S * (2 ^ M' : ℝ)) * (x / L ^ M) := by gcongr

/-! ### Part 2: Transfer to `Chebyshev.theta` and `Nat.primeCounting` -/

private lemma sqrt_isBigO_div_log_pow (M : ℕ) :
    Real.sqrt =O[atTop] (fun x : ℝ ↦ x / (Real.log x) ^ M) := by
  refine IsBigO.of_bound ((M.factorial : ℝ) * 2 ^ M) ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hlog_pos : 0 < Real.log x :=
    Real.log_pos (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hx)
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hexp_ge : (Real.log (Real.sqrt x)) ^ M / (M.factorial : ℝ) ≤ Real.sqrt x := by
    calc (Real.log (Real.sqrt x)) ^ M / (M.factorial : ℝ)
        ≤ Real.exp (Real.log (Real.sqrt x)) :=
          Real.pow_div_factorial_le_exp _ (by rw [Real.log_sqrt hx_pos.le]; positivity) M
      _ = Real.sqrt x := Real.exp_log hsqrt_pos
  have hlogM : (Real.log x) ^ M ≤ (M.factorial : ℝ) * 2 ^ M * Real.sqrt x := by
    have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hx_pos.le]; ring
    rw [h1, mul_pow]
    have hfac : (0 : ℝ) < M.factorial := Nat.cast_pos.mpr (Nat.factorial_pos M)
    rw [div_le_iff₀ hfac] at hexp_ge
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) M]
  rw [Real.norm_of_nonneg hsqrt_pos.le, Real.norm_of_nonneg (by positivity),
    mul_div_assoc', le_div_iff₀ (by positivity)]
  calc Real.sqrt x * (Real.log x) ^ M
      ≤ Real.sqrt x * ((M.factorial : ℝ) * 2 ^ M * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hlogM hsqrt_pos.le
    _ = (M.factorial : ℝ) * 2 ^ M * (Real.sqrt x * Real.sqrt x) := by ring
    _ = (M.factorial : ℝ) * 2 ^ M * x := by rw [Real.mul_self_sqrt hx_pos.le]

/-- **Super-logarithmic Prime Number Theorem for `Chebyshev.theta`**: for every `M : ℕ`,
$$\theta(x) - x = O\!\left(\frac{x}{(\log x)^M}\right) \qquad (x \to +\infty).$$ -/
theorem theta_sub_id_isBigO_div_log_pow (M : ℕ) :
    (fun x : ℝ ↦ Chebyshev.theta x - x) =O[atTop] (fun x : ℝ ↦ x / (Real.log x) ^ M) := by
  have h1 := psi_sub_id_isBigO_div_log_pow M
  have h2 : (fun x : ℝ ↦ Chebyshev.psi x - Chebyshev.theta x) =O[atTop] Real.sqrt :=
    Chebyshev.isBigO_psi_sub_theta_sqrt
  have hsub := h1.sub (h2.trans (sqrt_isBigO_div_log_pow M))
  refine hsub.congr' (.of_forall fun x ↦ ?_) (.of_forall fun _ ↦ rfl)
  ring

/-- **Super-logarithmic Prime Number Theorem for `π(x) - li(x)`**: for every `M : ℕ`,
$$\pi(x) - \mathrm{li}(x) = O\!\left(\frac{x}{(\log x)^M}\right) \qquad (x \to +\infty).$$ -/
theorem primeCounting_sub_logIntegral_isBigO_div_log_pow (M : ℕ) :
    (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) - logIntegral x) =O[atTop]
      (fun x : ℝ ↦ x / (Real.log x) ^ M) := by
  have hθ := theta_sub_id_isBigO_div_log_pow M
  rw [Asymptotics.isBigO_iff] at hθ
  obtain ⟨C, hC_ev⟩ := hθ
  rw [Filter.eventually_atTop] at hC_ev
  obtain ⟨X₀, hX₀⟩ := hC_ev
  set C' : ℝ := max C 0
  set X₁ : ℝ := max (max X₀ 4) (Real.exp 2)
  have hX₁_ge4 : 4 ≤ X₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hX₁_pos : 0 < X₁ := by linarith
  have hsqrt_isBigO := sqrt_isBigO_div_log_pow M
  have hconst_isBigO (A : ℝ) : (fun _ : ℝ ↦ A) =O[atTop] (fun x : ℝ ↦ x / (Real.log x) ^ M) := by
    have h1 : (fun _ : ℝ ↦ A) =O[atTop] Real.sqrt := by
      refine IsBigO.of_bound |A| ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg x)]
      exact le_mul_of_one_le_right (abs_nonneg A) (Real.one_le_sqrt.mpr hx)
    exact h1.trans hsqrt_isBigO
  have hterm1 : (fun x : ℝ ↦ (Chebyshev.theta x - x) / Real.log x) =O[atTop]
      (fun x : ℝ ↦ x / (Real.log x) ^ M) := by
    have h1 := theta_sub_id_isBigO_div_log_pow M
    have hinv : (fun x : ℝ ↦ (Real.log x)⁻¹) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have hlog1 : 1 ≤ Real.log x := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) hx
      rw [Real.norm_of_nonneg (by positivity), norm_one, mul_one]
      exact inv_le_one_of_one_le₀ hlog1
    refine (h1.mul hinv).congr'
      (.of_forall fun x ↦ by ring) (.of_forall fun x ↦ by ring)
  have hterm2 :
      (fun x : ℝ ↦ ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)) =O[atTop]
        (fun x : ℝ ↦ x / (Real.log x) ^ M) := by
    set K₁ : ℝ := (Real.log 4 + 1) / (Real.log 2) ^ 2
    set K₂ : ℝ := C' * 2 ^ (M + 2)
    have h1 :
        (fun x : ℝ ↦ ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2))
          =O[atTop]
          (fun x : ℝ ↦ K₁ * Real.sqrt x + K₂ * (x / (Real.log x) ^ M)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (X₁ ^ 2)] with x hx
      have hsqrt_ge : X₁ ≤ Real.sqrt x := by
        rw [← Real.sqrt_sq hX₁_pos.le]
        exact Real.sqrt_le_sqrt hx
      have hx_ge4 : 4 ≤ x := by nlinarith [hX₁_ge4]
      have hx_pos : 0 < x := by linarith
      have hsqrt_ge2 : 2 ≤ Real.sqrt x := by linarith
      have hsqrt_le : Real.sqrt x ≤ x := by
        have h1 : Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        rwa [Real.sqrt_sq hx_pos.le] at h1
      have hlogx_ge2 : 2 ≤ Real.log x := by
        have hge : Real.exp 2 ≤ x := by
          have : Real.exp 2 ≤ X₁ := le_max_right _ _
          have : X₁ ≤ X₁ ^ 2 := by nlinarith [hX₁_ge4]
          linarith
        rw [← Real.log_exp 2]
        exact Real.log_le_log (Real.exp_pos 2) hge
      have hint_all (a b : ℝ) (ha : 2 ≤ a) (hb : a ≤ b) :
          IntervalIntegrable (fun t : ℝ ↦ (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2))
            volume a b := by
        have hsub : Set.Icc a b ⊆ Set.Icc 2 b := Set.Icc_subset_Icc_left ha
        have h1 : IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t / (t * (Real.log t) ^ 2))
            volume a b :=
          intervalIntegrable_iff_integrableOn_Icc_of_le hb |>.mpr
            ((Chebyshev.integrableOn_theta_div_id_mul_log_sq b).mono_set hsub)
        have h2 : IntervalIntegrable (fun t : ℝ ↦ 1 / (Real.log t) ^ 2) volume a b :=
          Chebyshev.intervalIntegrable_one_div_log_sq (by linarith) (by linarith)
        refine (h1.sub h2).congr fun t ht ↦ ?_
        rw [uIoc_of_le hb] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        field_simp [ht0]
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hint_all 2 (Real.sqrt x) le_rfl hsqrt_ge2)
        (hint_all (Real.sqrt x) x hsqrt_ge2 hsqrt_le)).symm
      have hpart1 :
          |∫ t in (2 : ℝ)..Real.sqrt x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)| ≤
            K₁ * Real.sqrt x := by
        have hbound : ∀ t ∈ Icc (2 : ℝ) (Real.sqrt x),
            ‖(Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)‖ ≤ K₁ := by
          intro t ht
          have ht_pos : 0 < t := by linarith [ht.1]
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
          have hlogt_ge : Real.log 2 ≤ Real.log t := Real.log_le_log zero_lt_two ht.1
          have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le hlog2_pos hlogt_ge
          have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          have hnum : |Chebyshev.theta t - t| ≤ (Real.log 4 + 1) * t := by
            rw [abs_le]
            constructor
            · linarith [Chebyshev.theta_nonneg t, mul_nonneg hlog4_nn ht_pos.le]
            · linarith [Chebyshev.theta_le_log4_mul_x ht_pos.le]
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t * (Real.log t) ^ 2)]
          calc |Chebyshev.theta t - t| / (t * (Real.log t) ^ 2)
              ≤ ((Real.log 4 + 1) * t) / (t * (Real.log t) ^ 2) :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ = (Real.log 4 + 1) / (Real.log t) ^ 2 := by
                field_simp [ht_pos.ne']
            _ ≤ (Real.log 4 + 1) / (Real.log 2) ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (pow_le_pow_left₀ hlog2_pos.le hlogt_ge 2)
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (2 : ℝ))
          (b := Real.sqrt x) (C := K₁) fun t ht ↦ hbound t (by
            rw [uIoc_of_le hsqrt_ge2] at ht; exact ⟨ht.1.le, ht.2⟩)
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsqrt_ge2)] at hle
        have hK1_nn : 0 ≤ K₁ := by
          dsimp only [K₁]
          have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          positivity
        nlinarith
      have hpart2 :
          |∫ t in Real.sqrt x..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)| ≤
            K₂ * (x / (Real.log x) ^ M) := by
        have hlog_sqrt_pos : 0 < Real.log (Real.sqrt x) :=
          Real.log_pos (by linarith)
        have hbound : ∀ t ∈ Icc (Real.sqrt x) x,
            ‖(Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)‖ ≤
              C' / (Real.log (Real.sqrt x)) ^ (M + 2) := by
          intro t ht
          have ht_geX₀ : X₀ ≤ t := ((le_max_left X₀ 4).trans (le_max_left _ _)).trans
            (hsqrt_ge.trans ht.1)
          have ht_pos : 0 < t := by linarith [ht.1]
          have hlogt_ge : Real.log (Real.sqrt x) ≤ Real.log t :=
            Real.log_le_log (by positivity) ht.1
          have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le hlog_sqrt_pos hlogt_ge
          have hθt := hX₀ t ht_geX₀
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hθt
          have hθt' : |Chebyshev.theta t - t| ≤ C' * (t / (Real.log t) ^ M) :=
            hθt.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t * (Real.log t) ^ 2)]
          calc |Chebyshev.theta t - t| / (t * (Real.log t) ^ 2)
              ≤ (C' * (t / (Real.log t) ^ M)) / (t * (Real.log t) ^ 2) :=
                div_le_div_of_nonneg_right hθt' (by positivity)
            _ = C' / (Real.log t) ^ (M + 2) := by
                rw [pow_add]; field_simp [ht_pos.ne', hlogt_pos.ne']
            _ ≤ C' / (Real.log (Real.sqrt x)) ^ (M + 2) :=
                div_le_div_of_nonneg_left (le_max_right C 0) (by positivity)
                  (pow_le_pow_left₀ hlog_sqrt_pos.le hlogt_ge (M + 2))
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := Real.sqrt x) (b := x)
          (C := C' / (Real.log (Real.sqrt x)) ^ (M + 2)) fun t ht ↦ hbound t (by
            rw [uIoc_of_le hsqrt_le] at ht; exact ⟨ht.1.le, ht.2⟩)
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsqrt_le)] at hle
        have hlog_eq : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx_pos.le
        have hC'_nn : 0 ≤ C' := le_max_right C 0
        have hlogx_pow : (Real.log x) ^ M ≤ (Real.log x) ^ (M + 2) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        calc |∫ t in Real.sqrt x..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)|
            ≤ (C' / (Real.log (Real.sqrt x)) ^ (M + 2)) * (x - Real.sqrt x) := hle
          _ ≤ (C' / (Real.log (Real.sqrt x)) ^ (M + 2)) * x :=
              mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg x]) (by positivity)
          _ = K₂ * (x / (Real.log x) ^ (M + 2)) := by
              rw [hlog_eq, div_pow]; dsimp only [K₂]; field_simp [(by linarith : Real.log x ≠ 0)]
          _ ≤ K₂ * (x / (Real.log x) ^ M) := by gcongr
      rw [Real.norm_eq_abs, one_mul, Real.norm_of_nonneg (by
        have : 0 ≤ K₁ := by
          dsimp only [K₁]
          have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          positivity
        have : 0 ≤ K₂ := by dsimp only [K₂]; exact mul_nonneg (le_max_right C 0) (by positivity)
        positivity)]
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add hpart1 hpart2)
    have h2 : (fun x : ℝ ↦ K₁ * Real.sqrt x + K₂ * (x / (Real.log x) ^ M)) =O[atTop]
        (fun x : ℝ ↦ x / (Real.log x) ^ M) :=
      (hsqrt_isBigO.const_mul_left K₁).add ((isBigO_refl _ _).const_mul_left K₂)
    exact h1.trans h2
  have hcomb := (hterm1.add hterm2).sub (hconst_isBigO (liFinitePart 2 2))
  refine hcomb.congr' ?_ (.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hpi := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx
  have hoff := offsetLogIntegral_eq (k := 2) (by norm_num) (c := 2) (x := x)
    one_lt_two (by linarith)
  simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, Finset.range_one,
    Finset.sum_singleton, Nat.factorial_zero, zero_add, pow_one] at hoff
  have hint_sub :
      (∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * (Real.log t) ^ 2)) - offsetLogIntegral 2 2 x =
        ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2) := by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t / (t * (Real.log t) ^ 2))
        volume 2 x :=
      intervalIntegrable_iff_integrableOn_Icc_of_le hx |>.mpr
        (Chebyshev.integrableOn_theta_div_id_mul_log_sq x)
    have h2 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹ ^ 2) volume 2 x := by
      have h := Chebyshev.intervalIntegrable_one_div_log_sq (a := 2) (b := x)
        one_lt_two (by linarith)
      refine h.congr fun t _ ↦ ?_
      rw [one_div, inv_pow]
    rw [offsetLogIntegral_eq_integral, ← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    rw [inv_pow]
    field_simp [ht0]
  have hdiv_eq : (Chebyshev.theta x - x) / Real.log x =
      Chebyshev.theta x / Real.log x - x * (1 / Real.log x) := by ring
  rw [hpi]
  linarith [hoff, hint_sub, hdiv_eq]

/-! ### Part 3: Proposition 1.2 (Panaitopol's Asymptotic Expansion, `main.tex:154-160`) -/

/-- **Proposition 1.2 (Panaitopol, `main.tex:154-160`)**:
$$\frac{1}{\pi(x)} \sim \frac{\log x}{x}
  \left(1 - \frac{1}{\log x} - \sum_{n \ge 2} \frac{\mathcal{I}_n}{(\log x)^n}\right)$$
as $x \to +\infty$, proved unconditionally under standard Lean axioms. -/
theorem panaitopol_asymptotic_expansion :
    Asymptotics.HasAsymptoticExpansion (atTop : Filter ℝ)
      (fun x : ℝ ↦ ((Nat.primeCounting ⌊x⌋₊ : ℝ))⁻¹)
      (reciprocalCoeff 1) (reciprocalLogScale 1) :=
  hasAsymptoticExpansion_inv_of_sub_isBigO_all
    inv_logIntegral_hasAsymptoticExpansion (reciprocalCoeff_zero 1)
    primeCounting_sub_logIntegral_isBigO_div_log_pow

/-- **Proposition 1.2 (Panaitopol, `main.tex:154-160`)** stated directly in terms of the
indecomposable permutation counts `indecomposablePermCount n` ($\mathcal{I}_n$). -/
theorem panaitopol_asymptotic_expansion_indecomposable :
    Asymptotics.HasAsymptoticExpansion (atTop : Filter ℝ)
      (fun x : ℝ ↦ ((Nat.primeCounting ⌊x⌋₊ : ℝ))⁻¹)
      (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else if n = 1 then -1
        else -(indecomposablePermCount n : ℝ))
      (reciprocalLogScale 1) := by
  have hcoeff : (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else if n = 1 then -1
      else -(indecomposablePermCount n : ℝ)) = reciprocalCoeff 1 := by
    funext n
    match n with
    | 0 => simp [reciprocalCoeff_zero]
    | 1 => simp [reciprocalCoeff_one]
    | m + 2 => rw [reciprocalCoeff_one_add_two]; simp
  rw [hcoeff]
  exact panaitopol_asymptotic_expansion

/-- **Proposition 1.2 (Panaitopol, `main.tex:154-160`)** along natural numbers `n : ℕ → +∞`. -/
theorem panaitopol_asymptotic_expansion_nat :
    Asymptotics.HasAsymptoticExpansion (atTop : Filter ℕ)
      (fun n : ℕ ↦ ((Nat.primeCounting n : ℝ))⁻¹)
      (reciprocalCoeff 1) (fun k n ↦ reciprocalLogScale 1 k (n : ℝ)) := by
  rw [Asymptotics.hasAsymptoticExpansion_iff]
  intro N
  have h := (Asymptotics.hasAsymptoticExpansion_iff.mp
    panaitopol_asymptotic_expansion N).comp_tendsto tendsto_natCast_atTop_atTop
  refine h.congr' (.of_forall fun n ↦ ?_) (.of_forall fun _ ↦ rfl)
  simp [Function.comp_apply]

end Papers.arxiv_2412_19866
