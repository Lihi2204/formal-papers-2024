module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Han Yu, "Simultaneous and
   multiplicative Diophantine approximation on missing-digit fractals", arXiv:2412.12070,
   https://arxiv.org/abs/2412.12070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12070.Defs
public import Papers.arxiv_2412_12070.FourierDim
public import Papers.arxiv_2412_12070.MomentTransference
public import Papers.arxiv_2412_12070.BumpSetup
public import Papers.arxiv_2412_12070.ExpectationTransference
public import Papers.arxiv_2412_12070.VarianceTransference

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Variance Transference Principle Conclusion (Theorem 4.1 `\label{thm: VTP}`)

This module completes the proof of Theorem 4.1 of Chow–Yu, *Simultaneous and
multiplicative Diophantine approximation on missing-digit fractals* (`arXiv:2412.12070`), without
assuming any external `SatisfiesETP` hypothesis, proved completely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Combining the quantitative dyadic variance estimate (`abs_momentVN_sub_lebesgue_admissible_le` in
`VarianceTransference.lean`) with the per-box dyadic general ETP (`dyadic_general_ETP` in
`ExpectationTransference.lean`) under the §2.4 two-sided admissible-system bounds gives:
- `dyadic_etp_ratio_bound_of_mainAssumption`: geometric relative expectation error
  $|\sum_{n \in D_m} (E_n(\mu) - E_n(\lambda_k))| \le C_0 2^{-m/(2k)} \sum_{n \in D_m}
  E_n(\lambda_k)$ on every dyadic block $D_m = [2^{m-1}, 2^m)$ without any upper bound on $\#I_m$.
- `variance_transference_principle`, `satisfiesVTP_admissibleFunc`, and
  `variance_transference_principle_exists_tau`: full `SatisfiesVTPAlong` and `SatisfiesVTP`
  conclusions directly from `\eqref{MainAssumption}` and the §2.4 admissible-system bounds.

## Main declarations

- `Papers.arxiv_2412_12070.dyadic_etp_ratio_bound_of_mainAssumption`.
- `Papers.arxiv_2412_12070.variance_transference_principle`,
  `Papers.arxiv_2412_12070.satisfiesVTP_admissibleFunc`,
  `Papers.arxiv_2412_12070.variance_transference_principle_exists_tau`.

## Source correspondence

Corresponds to `GallagherOnFractals.tex` (`arXiv:2412.12070`), lines 1401–1404 (Theorem 4.1
`\label{thm: VTP}`) and lines 1608–1638 (§4.3 VTP conclusion).
-/

public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology ContDiff

namespace Papers.arxiv_2412_12070

open DiophantineApproximation

private lemma tendsto_two_pow_sub_one : Filter.Tendsto (fun M : ℕ ↦ 2 ^ M - 1) atTop atTop := by
  refine Filter.tendsto_atTop_mono (fun M ↦ ?_) tendsto_id
  have h1 : M + 1 ≤ 2 ^ M := by
    induction M with
    | zero => norm_num
    | succ M ih =>
      have : 1 ≤ 2 ^ M := Nat.one_le_two_pow
      rw [pow_succ]; omega
  dsimp only [id]; omega

/-- **Per-box dyadic ETP ratio bound under `\eqref{MainAssumption}`**: for every admissible
function system with two-sided bounds $c_d 2^{-(1 + (1 + \tau)/k) m} \le \mathfrak{d}_m \le 1/2$
and $c_1 2^{-\tau m} \mathfrak{d}_m \le d_{m,i,j} \le C_2 2^{\tau m} \mathfrak{d}_m$ and
$(3k + 5)\tau < \frac{k-1}{k} - (k - s)(1 + \frac{1}{k})$, the dyadic block expectation error
satisfies $|\sum_{n \in D_m} (E_n(\mu) - E_n(\lambda_k))| \le C_0 2^{-m/(2k)} \sum_{n \in D_m}
E_n(\lambda_k)$ for all $m \ge 1$ (with no cardinality assumption on $I_m$). -/
theorem dyadic_etp_ratio_bound_of_mainAssumption {k : ℕ} (hk : 1 ≤ k)
    (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0)
    {s τ c₁ C₂ c_d : ℝ} (hs_gt : (k : ℝ) - ((k : ℝ) - 1) / ((k : ℝ) + 1) < s)
    (hs_lt : s < fourierL1Dim μ) (hτ_pos : 0 < τ)
    (hτ_small : (3 * (k : ℝ) + 5) * τ <
      ((k : ℝ) - 1) / (k : ℝ) - ((k : ℝ) - s) * (1 + 1 / (k : ℝ)))
    (hc₁ : 0 < c₁) (hC₂ : 0 < C₂) (hc_d : 0 < c_d)
    {w : ℝ → ℝ} (hw_smooth : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w)
    (hw_int : 0 < ∫ t : ℝ, w t) (y : Fin k → ℝ)
    {ι : Type*} (I : ℕ → Finset ι) (d : ℕ → ι → Fin k → ℝ) (fd : ℕ → ℝ)
    (hfd_lb : ∀ (m : ℕ), 1 ≤ m → c_d * (2 : ℝ) ^ (-(1 + (1 + τ) / (k : ℝ)) * (m : ℝ)) ≤ fd m)
    (hfd_ub : ∀ (m : ℕ), 1 ≤ m → fd m ≤ 1 / 2)
    (hd_lb : ∀ (m : ℕ), 1 ≤ m → ∀ i ∈ I m, ∀ j : Fin k,
      c₁ * (2 : ℝ) ^ (-τ * (m : ℝ)) * fd m ≤ d m i j)
    (hd_ub : ∀ (m : ℕ), 1 ≤ m → ∀ i ∈ I m, ∀ j : Fin k,
      d m i j ≤ C₂ * (2 : ℝ) ^ (τ * (m : ℝ)) * fd m) :
    ∃ C₀ > (0 : ℝ), ∀ (m : ℕ), 1 ≤ m →
      |∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
          (cubeIntegral μ (admissibleFunc w y I d n) -
            lebesgueCubeIntegral (admissibleFunc w y I d n))| ≤
        C₀ * (2 : ℝ) ^ (-(1 / (2 * (k : ℝ))) * (m : ℝ)) *
          ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
            lebesgueCubeIntegral (admissibleFunc w y I d n) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hμ_pos : 0 < μ (Set.Icc (0 : Fin k → ℝ) 1) := by
    rw [(prob_compl_eq_zero_iff isClosed_Icc.measurableSet).mp hμ_supp]; exact zero_lt_one
  let κ : ℝ := fourierL1Dim μ
  have hκ_le : κ ≤ (k : ℝ) := by
    dsimp only [κ]; rw [fourierL1Dim_def]; exact fourierLtDim_le_dim zero_le_one μ hμ_pos
  have hks_lt1 : (k : ℝ) - s < 1 := by
    have hlt : ((k : ℝ) - 1) / ((k : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  let ε : ℝ := min 1 (1 / (2 * (k : ℝ) * (4 + 2 * τ)))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_small : (4 + 2 * τ) * ε ≤ 1 / (2 * (k : ℝ)) := by
    have hle : ε ≤ 1 / (2 * (k : ℝ) * (4 + 2 * τ)) := min_le_right _ _
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ) * (4 + 2 * τ))).mp hle
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))]; linarith
  have hexp_le : -1 + (3 * (k : ℝ) + ε) * τ + ε +
      (1 + (1 + τ) / (k : ℝ)) * ((k : ℝ) - κ + ε) ≤ -(1 / (2 * (k : ℝ))) := by
    have h1 : (k : ℝ) - κ + ε ≤ (k : ℝ) - s + ε := by linarith
    have h2 : (1 + (1 + τ) / (k : ℝ)) * ((k : ℝ) - κ + ε) ≤
        (1 + (1 + τ) / (k : ℝ)) * ((k : ℝ) - s + ε) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (τ / (k : ℝ)) * ((k : ℝ) - s) ≤ τ := by
      have hks_nn : 0 ≤ (k : ℝ) - s := by linarith
      have htk : τ / (k : ℝ) ≤ τ := div_le_self hτ_pos.le hk1R
      nlinarith
    have h4 : 1 + (1 + τ) / (k : ℝ) ≤ 2 + τ := by
      have hdiv : (1 + τ) / (k : ℝ) ≤ 1 + τ := div_le_self (by positivity) hk1R
      linarith
    have h5 : ε * τ + ε + (1 + (1 + τ) / (k : ℝ)) * ε ≤ (4 + 2 * τ) * ε := by nlinarith
    have hsplit : (1 + (1 + τ) / (k : ℝ)) * ((k : ℝ) - s + ε) =
        (1 + 1 / (k : ℝ)) * ((k : ℝ) - s) + (τ / (k : ℝ)) * ((k : ℝ) - s) +
          (1 + (1 + τ) / (k : ℝ)) * ε := by ring
    have hγ : -1 + (1 + 1 / (k : ℝ)) * ((k : ℝ) - s) + (3 * (k : ℝ) + 1) * τ <
        -(1 / (k : ℝ)) := by
      have hrew : ((k : ℝ) - 1) / (k : ℝ) = 1 - 1 / (k : ℝ) := by field_simp [hk_pos.ne']
      rw [hrew] at hτ_small
      nlinarith
    have hhalf : -(1 / (k : ℝ)) + 1 / (2 * (k : ℝ)) = -(1 / (2 * (k : ℝ))) := by
      field_simp [hk_pos.ne']; ring
    linarith
  let c₁' : ℝ := c₁ * (2 : ℝ) ^ (-τ)
  let C₂' : ℝ := C₂ * (2 : ℝ) ^ τ
  have hc₁' : 0 < c₁' := by positivity
  have hC₂' : 0 < C₂' := by positivity
  obtain ⟨Cetp, hCetp, hETP⟩ :=
    dyadic_general_ETP hw_smooth hw_supp y μ hμ_supp hτ_pos.le hc₁' hC₂' hε_pos
  let c_low : ℝ := (c₁ * ∫ t : ℝ, w t) ^ k
  have hc_low : 0 < c_low := by positivity
  let α : ℝ := (k : ℝ) - κ + ε
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  let C₀ : ℝ := Cetp * (2 : ℝ) ^ (1 - (2 * (k : ℝ) + ε) * τ - ε) * c_d ^ (-α) / c_low
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀_pos, fun m hm ↦ ?_⟩
  let N : ℕ := 2 ^ (m - 1)
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have h2N : 2 * N = 2 ^ m := by
    dsimp only [N]; rw [← pow_succ', Nat.sub_add_cancel hm]
  have hIco_eq : Finset.Ico (2 ^ (m - 1)) (2 ^ m) = Finset.Ico N (2 * N) := by rw [h2N]
  have hfd_pos : 0 < fd m :=
    lt_of_lt_of_le (by positivity) (hfd_lb m hm)
  have hd_pos : ∀ i ∈ I m, ∀ j : Fin k, 0 < d m i j := fun i hi j ↦
    lt_of_lt_of_le (by positivity) (hd_lb m hm i hi j)
  have hswap_diff : (∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
        (cubeIntegral μ (admissibleFunc w y I d n) -
          lebesgueCubeIntegral (admissibleFunc w y I d n))) =
      ∑ i ∈ I m, dyadicETPError μ w y (d m i) N := by
    have hterm : ∀ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
        cubeIntegral μ (admissibleFunc w y I d n) -
          lebesgueCubeIntegral (admissibleFunc w y I d n) =
        ∑ i ∈ I m, (cubeIntegral μ (periodizedRectBump w y n (d m i)) -
          lebesgueCubeIntegral (periodizedRectBump w y n (d m i))) := fun n hn ↦ by
      have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hn).1
      have hfn : admissibleFunc w y I d n =
          fun x ↦ ∑ i ∈ I m, periodizedRectBump w y n (d m i) x :=
        funext fun x ↦ admissibleFunc_eq_sum_of_mem_Ico w y I d hm hn x
      have hint_vol : ∀ i ∈ I m,
          IntegrableOn (periodizedRectBump w y n (d m i)) (Set.Icc (0 : Fin k → ℝ) 1) volume :=
        fun i hi ↦ by
          have h1 := (memLp_periodizedRectBump hw_smooth.continuous hw_supp hn1 (hd_pos i hi) y
            (unitCubeLebesgue k)).integrable one_le_two
          rwa [unitCubeLebesgue_def] at h1
      rw [hfn, cubeIntegral_def, lebesgueCubeIntegral_def,
        integral_finsetSum _ fun i hi ↦
          ((memLp_periodizedRectBump hw_smooth.continuous hw_supp hn1 (hd_pos i hi) y
            μ).integrable one_le_two).integrableOn,
        integral_finsetSum _ hint_vol, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [cubeIntegral_def, lebesgueCubeIntegral_def]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dyadicETPError_def, hIco_eq]
  have hswap_lam : (∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
        lebesgueCubeIntegral (admissibleFunc w y I d n)) =
      ∑ i ∈ I m, ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
        lebesgueCubeIntegral (periodizedRectBump w y n (d m i)) := by
    have hterm : ∀ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
        lebesgueCubeIntegral (admissibleFunc w y I d n) =
        ∑ i ∈ I m, lebesgueCubeIntegral (periodizedRectBump w y n (d m i)) := fun n hn ↦ by
      have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hn).1
      have hfn : admissibleFunc w y I d n =
          fun x ↦ ∑ i ∈ I m, periodizedRectBump w y n (d m i) x :=
        funext fun x ↦ admissibleFunc_eq_sum_of_mem_Ico w y I d hm hn x
      have hint_vol : ∀ i ∈ I m,
          IntegrableOn (periodizedRectBump w y n (d m i)) (Set.Icc (0 : Fin k → ℝ) 1) volume :=
        fun i hi ↦ by
          have h1 := (memLp_periodizedRectBump hw_smooth.continuous hw_supp hn1 (hd_pos i hi) y
            (unitCubeLebesgue k)).integrable one_le_two
          rwa [unitCubeLebesgue_def] at h1
      rw [hfn, lebesgueCubeIntegral_def, integral_finsetSum _ hint_vol]
      exact Finset.sum_congr rfl fun _ _ ↦ (lebesgueCubeIntegral_def _).symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hper_box : ∀ i ∈ I m,
      |dyadicETPError μ w y (d m i) N| ≤
        C₀ * (2 : ℝ) ^ (-(1 / (2 * (k : ℝ))) * (m : ℝ)) *
          ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
            lebesgueCubeIntegral (periodizedRectBump w y n (d m i)) := fun i hi ↦ by
    have hN_cast : (N : ℝ) = (2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ (m : ℝ) := by
      dsimp only [N]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (m - 1),
        ← Real.rpow_add two_pos, Nat.cast_sub hm, Nat.cast_one]
      congr 1; ring
    have hd_box : ∀ j : Fin k,
        c₁' * (N : ℝ) ^ (-τ) * fd m ≤ d m i j ∧ d m i j ≤ C₂' * (N : ℝ) ^ τ * fd m := fun j ↦ by
      have hNm : ∀ e : ℝ, (2 : ℝ) ^ e * (N : ℝ) ^ e = (2 : ℝ) ^ (e * (m : ℝ)) := fun e ↦ by
        rw [hN_cast, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, ← mul_assoc,
          ← Real.rpow_add two_pos, mul_comm (m : ℝ) e]
        have : e + (-1 : ℝ) * e = 0 := by ring
        rw [this, Real.rpow_zero, one_mul]
      constructor
      · calc c₁' * (N : ℝ) ^ (-τ) * fd m
            = c₁ * ((2 : ℝ) ^ (-τ) * (N : ℝ) ^ (-τ)) * fd m := by dsimp only [c₁']; ring
          _ = c₁ * (2 : ℝ) ^ (-τ * (m : ℝ)) * fd m := by rw [hNm (-τ)]
          _ ≤ d m i j := hd_lb m hm i hi j
      · calc d m i j ≤ C₂ * (2 : ℝ) ^ (τ * (m : ℝ)) * fd m := hd_ub m hm i hi j
          _ = C₂ * ((2 : ℝ) ^ τ * (N : ℝ) ^ τ) * fd m := by rw [hNm τ]
          _ = C₂' * (N : ℝ) ^ τ * fd m := by dsimp only [C₂']; ring
    have hetp_i := hETP N hN1 (fd m) hfd_pos (hfd_ub m hm) (d m i) hd_box
    have hu_ge : c_low * (N : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-(k : ℝ) * τ * (m : ℝ)) * (fd m) ^ k ≤
        ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
          lebesgueCubeIntegral (periodizedRectBump w y n (d m i)) := by
      have hprod_ge : c₁ ^ k * (2 : ℝ) ^ (-(k : ℝ) * τ * (m : ℝ)) * (fd m) ^ k ≤
          ∏ j : Fin k, d m i j := by
        calc c₁ ^ k * (2 : ℝ) ^ (-(k : ℝ) * τ * (m : ℝ)) * (fd m) ^ k
            = (c₁ * (2 : ℝ) ^ (-τ * (m : ℝ)) * fd m) ^ k := by
              have hpow : ((2 : ℝ) ^ (-τ * (m : ℝ))) ^ k = (2 : ℝ) ^ (-(k : ℝ) * τ * (m : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
              rw [mul_pow, mul_pow, hpow]
          _ = ∏ _j : Fin k, (c₁ * (2 : ℝ) ^ (-τ * (m : ℝ)) * fd m) := by simp
          _ ≤ ∏ j : Fin k, d m i j :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hd_lb m hm i hi j
      have hterm_ge : ∀ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
          c_low * (N : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℝ) * τ * (m : ℝ)) * (fd m) ^ k ≤
            lebesgueCubeIntegral (periodizedRectBump w y n (d m i)) := fun n hn ↦ by
        have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hn).1
        have hN_le_n : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
        rw [lebesgueCubeIntegral_def, lebesgueCubeIntegral_periodizedRectBump hw_smooth.continuous
          hw_supp hn1 (hd_pos i hi) y]
        calc c_low * (N : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℝ) * τ * (m : ℝ)) * (fd m) ^ k
            = (N : ℝ) ^ k * (c₁ ^ k * (2 : ℝ) ^ (-(k : ℝ) * τ * (m : ℝ)) * (fd m) ^ k) *
                (∫ t : ℝ, w t) ^ k := by dsimp only [c_low]; rw [mul_pow]; ring
          _ ≤ (n : ℝ) ^ k * (∏ j : Fin k, d m i j) * (∫ t : ℝ, w t) ^ k := by gcongr
      have hcard : ((Finset.Ico (2 ^ (m - 1)) (2 ^ m)).card : ℝ) = (N : ℝ) := by
        rw [hIco_eq, Nat.card_Ico, show 2 * N - N = N by omega]
      calc c_low * (N : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-(k : ℝ) * τ * (m : ℝ)) * (fd m) ^ k
          = (N : ℝ) * (c_low * (N : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℝ) * τ * (m : ℝ)) * (fd m) ^ k) := by
            rw [pow_succ]; ring
        _ = ∑ _n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
              (c_low * (N : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℝ) * τ * (m : ℝ)) * (fd m) ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
              lebesgueCubeIntegral (periodizedRectBump w y n (d m i)) :=
            Finset.sum_le_sum hterm_ge
    have hfd_neg_le : (fd m) ^ (-α) ≤
        c_d ^ (-α) * (2 : ℝ) ^ ((1 + (1 + τ) / (k : ℝ)) * α * (m : ℝ)) := by
      have h1 : (fd m) ^ (-α) ≤ (c_d * (2 : ℝ) ^ (-(1 + (1 + τ) / (k : ℝ)) * (m : ℝ))) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (hfd_lb m hm) (neg_nonpos.mpr hα_pos.le)
      refine h1.trans_eq ?_
      rw [Real.mul_rpow hc_d.le (by positivity), ← Real.rpow_mul two_pos.le]
      congr 2; ring
    have hfd_split : (fd m) ^ (κ - ε) = (fd m) ^ (-α) * (fd m) ^ k := by
      rw [← Real.rpow_natCast (fd m) k, ← Real.rpow_add hfd_pos]; congr 1; dsimp only [α]; ring
    have hN_split : (N : ℝ) ^ ((k : ℝ) + (2 * (k : ℝ) + ε) * τ + ε) =
        (2 : ℝ) ^ (1 - (2 * (k : ℝ) + ε) * τ - ε) *
          (2 : ℝ) ^ ((-1 + (2 * (k : ℝ) + ε) * τ + ε) * (m : ℝ)) * (N : ℝ) ^ (k + 1) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have h1 : (N : ℝ) ^ ((k : ℝ) + (2 * (k : ℝ) + ε) * τ + ε) =
          (N : ℝ) ^ (-1 + (2 * (k : ℝ) + ε) * τ + ε) * (N : ℝ) ^ (k + 1) := by
        rw [← Real.rpow_natCast (N : ℝ) (k + 1), ← Real.rpow_add hNpos, Nat.cast_add, Nat.cast_one]
        congr 1; ring
      rw [h1, hN_cast, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le]
      congr 1; congr 1
      · congr 1; ring
      · congr 1; ring
    have h2_comb : (2 : ℝ) ^ ((-1 + (2 * (k : ℝ) + ε) * τ + ε) * (m : ℝ)) *
        (2 : ℝ) ^ ((1 + (1 + τ) / (k : ℝ)) * α * (m : ℝ)) ≤
        (2 : ℝ) ^ (-(1 / (2 * (k : ℝ))) * (m : ℝ)) *
          (2 : ℝ) ^ (-(k : ℝ) * τ * (m : ℝ)) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hfac : ((-1 + (2 * (k : ℝ) + ε) * τ + ε) * (m : ℝ) +
            (1 + (1 + τ) / (k : ℝ)) * α * (m : ℝ)) -
          (-(1 / (2 * (k : ℝ))) * (m : ℝ) + -(k : ℝ) * τ * (m : ℝ)) =
          ((-1 + (3 * (k : ℝ) + ε) * τ + ε +
            (1 + (1 + τ) / (k : ℝ)) * ((k : ℝ) - κ + ε)) + 1 / (2 * (k : ℝ))) * (m : ℝ) := by
        dsimp only [α]; ring
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hle0 : ((-1 + (3 * (k : ℝ) + ε) * τ + ε +
            (1 + (1 + τ) / (k : ℝ)) * ((k : ℝ) - κ + ε)) + 1 / (2 * (k : ℝ))) * (m : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hm_nn
      linarith
    calc |dyadicETPError μ w y (d m i) N|
        ≤ Cetp * (N : ℝ) ^ ((k : ℝ) + (2 * (k : ℝ) + ε) * τ + ε) * (fd m) ^ (κ - ε) := hetp_i
      _ = Cetp * (2 : ℝ) ^ (1 - (2 * (k : ℝ) + ε) * τ - ε) *
            (2 : ℝ) ^ ((-1 + (2 * (k : ℝ) + ε) * τ + ε) * (m : ℝ)) * (fd m) ^ (-α) *
            ((N : ℝ) ^ (k + 1) * (fd m) ^ k) := by
          rw [hN_split, hfd_split]; ring
      _ ≤ Cetp * (2 : ℝ) ^ (1 - (2 * (k : ℝ) + ε) * τ - ε) *
            (2 : ℝ) ^ ((-1 + (2 * (k : ℝ) + ε) * τ + ε) * (m : ℝ)) *
            (c_d ^ (-α) * (2 : ℝ) ^ ((1 + (1 + τ) / (k : ℝ)) * α * (m : ℝ))) *
            ((N : ℝ) ^ (k + 1) * (fd m) ^ k) := by gcongr
      _ = (Cetp * (2 : ℝ) ^ (1 - (2 * (k : ℝ) + ε) * τ - ε) * c_d ^ (-α)) *
            ((2 : ℝ) ^ ((-1 + (2 * (k : ℝ) + ε) * τ + ε) * (m : ℝ)) *
              (2 : ℝ) ^ ((1 + (1 + τ) / (k : ℝ)) * α * (m : ℝ))) *
            ((N : ℝ) ^ (k + 1) * (fd m) ^ k) := by ring
      _ ≤ (Cetp * (2 : ℝ) ^ (1 - (2 * (k : ℝ) + ε) * τ - ε) * c_d ^ (-α)) *
            ((2 : ℝ) ^ (-(1 / (2 * (k : ℝ))) * (m : ℝ)) *
              (2 : ℝ) ^ (-(k : ℝ) * τ * (m : ℝ))) *
            ((N : ℝ) ^ (k + 1) * (fd m) ^ k) := by gcongr
      _ = C₀ * (2 : ℝ) ^ (-(1 / (2 * (k : ℝ))) * (m : ℝ)) *
            (c_low * (N : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-(k : ℝ) * τ * (m : ℝ)) * (fd m) ^ k) := by
          dsimp only [C₀]; field_simp [hc_low.ne']
      _ ≤ C₀ * (2 : ℝ) ^ (-(1 / (2 * (k : ℝ))) * (m : ℝ)) *
            ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
              lebesgueCubeIntegral (periodizedRectBump w y n (d m i)) := by gcongr
  rw [hswap_diff, hswap_lam, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hper_box)

private lemma eventually_half_momentEN_le_of_dyadic_ratio {k : ℕ}
    {μ : Measure (Fin k → ℝ)} {f : ℕ → (Fin k → ℝ) → ℝ}
    (hf_nn : ∀ n x, 0 ≤ f n x) {C₀ δ : ℝ} (hC₀ : 0 < C₀) (hδ : 0 < δ)
    (hdyad : ∀ (m : ℕ), 1 ≤ m →
      |∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
          (cubeIntegral μ (f n) - lebesgueCubeIntegral (f n))| ≤
        C₀ * (2 : ℝ) ^ (-δ * (m : ℝ)) *
          ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m), lebesgueCubeIntegral (f n))
    (htend : Filter.Tendsto (fun M : ℕ ↦ momentEN (unitCubeLebesgue k) f (2 ^ M - 1))
      atTop atTop) :
    ∀ᶠ M in atTop,
      (1 / 2 : ℝ) * momentEN (unitCubeLebesgue k) f (2 ^ M - 1) ≤ momentEN μ f (2 ^ M - 1) := by
  let u : ℕ → ℝ := fun m ↦ ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m), lebesgueCubeIntegral (f n)
  have hu_nn : ∀ m, 0 ≤ u m := fun m ↦ Finset.sum_nonneg fun n _ ↦ by
    rw [lebesgueCubeIntegral_def]
    exact setIntegral_nonneg isClosed_Icc.measurableSet fun x _ ↦ hf_nn n x
  have hE_lam : ∀ M : ℕ, momentEN (unitCubeLebesgue k) f (2 ^ M - 1) =
      ∑ m ∈ Finset.Icc 1 M, u m := fun M ↦ by
    rw [momentEN_def, finset_Icc_two_pow_sub_one_eq_biUnion M,
      Finset.sum_biUnion (pairwiseDisjoint_dyadic_Ico M)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun n _ ↦
      cubeIntegral_unitCubeLebesgue (f n)
  have hdiff_eq : ∀ M : ℕ,
      momentEN μ f (2 ^ M - 1) - momentEN (unitCubeLebesgue k) f (2 ^ M - 1) =
      ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
        (cubeIntegral μ (f n) - lebesgueCubeIntegral (f n)) := fun M ↦ by
    rw [momentEN_def, momentEN_def, ← Finset.sum_sub_distrib,
      finset_Icc_two_pow_sub_one_eq_biUnion M, Finset.sum_biUnion (pairwiseDisjoint_dyadic_Ico M)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun n _ ↦ by
      rw [cubeIntegral_unitCubeLebesgue]
  have htend_pow : Filter.Tendsto (fun m : ℕ ↦ C₀ * (2 : ℝ) ^ (-δ * (m : ℝ))) atTop (𝓝 0) := by
    have hr : (2 : ℝ) ^ (-δ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hδ)
    have hgeo := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).const_mul C₀
    rw [mul_zero] at hgeo
    have heq : (fun m : ℕ ↦ C₀ * (2 : ℝ) ^ (-δ * (m : ℝ))) =
        fun m : ℕ ↦ C₀ * ((2 : ℝ) ^ (-δ)) ^ m := by
      ext m; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) m, ← Real.rpow_mul two_pos.le]
    rwa [heq]
  obtain ⟨M₀, hM₀⟩ :=
    ((tendsto_order.mp htend_pow).2 (1 / 4) (by norm_num)).exists_forall_of_atTop
  let B : ℝ := C₀ * ∑ m ∈ Finset.Icc 1 M₀, u m
  have hB_nn : 0 ≤ B := mul_nonneg hC₀.le (Finset.sum_nonneg fun _ _ ↦ hu_nn _)
  have hdiff_le : ∀ M : ℕ,
      |momentEN μ f (2 ^ M - 1) - momentEN (unitCubeLebesgue k) f (2 ^ M - 1)| ≤
        B + (1 / 4 : ℝ) * momentEN (unitCubeLebesgue k) f (2 ^ M - 1) := fun M ↦ by
    rw [hdiff_eq M]
    have hterm : ∀ m ∈ Finset.Icc 1 M,
        C₀ * (2 : ℝ) ^ (-δ * (m : ℝ)) * u m ≤
          (if m ≤ M₀ then C₀ * u m else 0) + (1 / 4 : ℝ) * u m := fun m _ ↦ by
      split_ifs with hle
      · have h1 : (2 : ℝ) ^ (-δ * (m : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos one_le_two
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (Nat.cast_nonneg m))
        have h2 : C₀ * (2 : ℝ) ^ (-δ * (m : ℝ)) * u m ≤ C₀ * u m := by
          nlinarith [mul_nonneg hC₀.le (hu_nn m)]
        linarith [hu_nn m]
      · push Not at hle
        rw [zero_add]
        exact mul_le_mul_of_nonneg_right (hM₀ m hle.le).le (hu_nn m)
    have hpart1 : ∑ m ∈ Finset.Icc 1 M, (if m ≤ M₀ then C₀ * u m else 0) ≤ B := by
      rw [← Finset.sum_filter]
      calc ∑ m ∈ (Finset.Icc 1 M).filter (· ≤ M₀), C₀ * u m
          ≤ ∑ m ∈ Finset.Icc 1 M₀, C₀ * u m := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              (fun _ _ _ ↦ mul_nonneg hC₀.le (hu_nn _))
            intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
            exact ⟨hm.1.1, hm.2⟩
        _ = B := (Finset.mul_sum _ _ _).symm
    calc |∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
            (cubeIntegral μ (f n) - lebesgueCubeIntegral (f n))|
        ≤ ∑ m ∈ Finset.Icc 1 M, |∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
            (cubeIntegral μ (f n) - lebesgueCubeIntegral (f n))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 M, C₀ * (2 : ℝ) ^ (-δ * (m : ℝ)) * u m :=
          Finset.sum_le_sum fun m hm ↦ hdyad m (Finset.mem_Icc.mp hm).1
      _ ≤ ∑ m ∈ Finset.Icc 1 M, ((if m ≤ M₀ then C₀ * u m else 0) + (1 / 4 : ℝ) * u m) :=
          Finset.sum_le_sum hterm
      _ = (∑ m ∈ Finset.Icc 1 M, if m ≤ M₀ then C₀ * u m else 0) +
            (1 / 4 : ℝ) * momentEN (unitCubeLebesgue k) f (2 ^ M - 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hE_lam M]
      _ ≤ B + (1 / 4 : ℝ) * momentEN (unitCubeLebesgue k) f (2 ^ M - 1) := by linarith
  filter_upwards [htend.eventually (Filter.eventually_ge_atTop (4 * B + 1))] with M hEM
  have hlo := (abs_le.mp (hdiff_le M)).1
  linarith

/-- **Variance Transference Principle (Theorem 4.1 `\label{thm: VTP}`, explicit quantitative
threshold)**: let $k \ge 1$ and let $\mu$ be a Borel probability measure supported on $[0, 1]^k$
satisfying `\eqref{MainAssumption}` with $k - \frac{k-1}{k+1} < s < \dim_{\ell^1}(\mu)$. For any
admissible function system `f = admissibleFunc w y I d` satisfying the §2.4 two-sided bounds with
small parameter $\tau > 0$ satisfying $(3k + 5)\tau < \frac{k-1}{k} - (k - s)(1 + \frac{1}{k})$,
`SatisfiesVTPAlong μ f (fun M ↦ 2 ^ M - 1)` holds (with no external `SatisfiesETP` assumption). -/
theorem variance_transference_principle {k : ℕ} (hk : 1 ≤ k)
    (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0)
    {s τ c₁ C₂ c_d : ℝ} (hs_gt : (k : ℝ) - ((k : ℝ) - 1) / ((k : ℝ) + 1) < s)
    (hs_lt : s < fourierL1Dim μ) (hτ_pos : 0 < τ)
    (hτ_small : (3 * (k : ℝ) + 5) * τ <
      ((k : ℝ) - 1) / (k : ℝ) - ((k : ℝ) - s) * (1 + 1 / (k : ℝ)))
    (hc₁ : 0 < c₁) (hC₂ : 0 < C₂) (hc_d : 0 < c_d)
    {w : ℝ → ℝ} (hw_smooth : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w)
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_int : 0 < ∫ t : ℝ, w t) (y : Fin k → ℝ)
    {ι : Type*} (I : ℕ → Finset ι) (d : ℕ → ι → Fin k → ℝ) (fd : ℕ → ℝ)
    (hfd_lb : ∀ (m : ℕ), 1 ≤ m → c_d * (2 : ℝ) ^ (-(1 + (1 + τ) / (k : ℝ)) * (m : ℝ)) ≤ fd m)
    (hfd_ub : ∀ (m : ℕ), 1 ≤ m → fd m ≤ 1 / 2)
    (hd_lb : ∀ (m : ℕ), 1 ≤ m → ∀ i ∈ I m, ∀ j : Fin k,
      c₁ * (2 : ℝ) ^ (-τ * (m : ℝ)) * fd m ≤ d m i j)
    (hd_ub : ∀ (m : ℕ), 1 ≤ m → ∀ i ∈ I m, ∀ j : Fin k,
      d m i j ≤ C₂ * (2 : ℝ) ^ (τ * (m : ℝ)) * fd m)
    (hd_vol : ∀ (m : ℕ), 1 ≤ m → ∃ V_m : ℝ, ∀ i ∈ I m, ∏ j : Fin k, d m i j = V_m) :
    SatisfiesVTPAlong μ (admissibleFunc w y I d) (fun M ↦ 2 ^ M - 1) := by
  let f := admissibleFunc w y I d
  have hf_nn : ∀ n x, 0 ≤ f n x := admissibleFunc_nonneg hw_nonneg y I d
  have hτ_vtp : ((k : ℝ) + 5) * τ <
      ((k : ℝ) - 1) / (k : ℝ) - ((k : ℝ) - s) * (1 + 1 / (k : ℝ)) := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  obtain ⟨C_vtp, hCvtp, δ, hδ, hV_dyad⟩ := abs_momentVN_sub_lebesgue_admissible_le hk μ hμ_supp
    hs_gt hs_lt hτ_pos hτ_vtp hc₁ hc_d hw_smooth hw_supp hw_nonneg hw_int y I d fd hfd_lb
    hd_lb hd_vol
  obtain ⟨C₀, hC₀, hdyad_etp⟩ := dyadic_etp_ratio_bound_of_mainAssumption hk μ hμ_supp hs_gt hs_lt
    hτ_pos hτ_small hc₁ hC₂ hc_d hw_smooth hw_supp hw_int y I d fd hfd_lb hfd_ub hd_lb hd_ub
  let u : ℕ → ℝ := fun m ↦ ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m), lebesgueCubeIntegral (f n)
  have hu_nn : ∀ m, 0 ≤ u m := fun m ↦ Finset.sum_nonneg fun n _ ↦ by
    rw [lebesgueCubeIntegral_def]
    exact setIntegral_nonneg isClosed_Icc.measurableSet fun x _ ↦ hf_nn n x
  have hE_eq : ∀ M : ℕ, momentEN (unitCubeLebesgue k) f (2 ^ M - 1) =
      ∑ m ∈ Finset.Icc 1 M, u m := fun M ↦ by
    rw [momentEN_def, finset_Icc_two_pow_sub_one_eq_biUnion M,
      Finset.sum_biUnion (pairwiseDisjoint_dyadic_Ico M)]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    exact cubeIntegral_unitCubeLebesgue (f n)
  by_cases hbdd : ∃ K : ℝ, ∀ M : ℕ, momentEN (unitCubeLebesgue k) f (2 ^ M - 1) ≤ K
  · obtain ⟨K, hK⟩ := hbdd
    have hK_nn : 0 ≤ K := (momentEN_nonneg (unitCubeLebesgue k) hf_nn 0).trans (hK 0)
    rw [satisfiesVTPAlong_def]
    refine ⟨tendsto_two_pow_sub_one,
      fun M ↦ momentVN μ f (2 ^ M - 1) - momentVN (unitCubeLebesgue k) f (2 ^ M - 1),
      C_vtp * K ^ 2, by positivity, fun M ↦ ?_,
      fun ε hε ↦ Eventually.of_forall fun M ↦ by
        dsimp only [f]; simp only [sub_self, abs_zero]; positivity⟩
    refine (hV_dyad M).trans ?_
    have hsum_le : ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc m M,
        u m * u m' * (2 : ℝ) ^ (-δ * (m' : ℝ)) ≤ K ^ 2 := by
      calc ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc m M,
            u m * u m' * (2 : ℝ) ^ (-δ * (m' : ℝ))
          ≤ ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc 1 M, u m * u m' * 1 := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hsub : Finset.Icc m M ⊆ Finset.Icc 1 M :=
              Finset.Icc_subset_Icc_left (Finset.mem_Icc.mp hm).1
            refine (Finset.sum_le_sum fun m' _ ↦ ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
                mul_nonneg (mul_nonneg (hu_nn _) (hu_nn _)) zero_le_one)
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hu_nn m) (hu_nn m'))
            exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (Nat.cast_nonneg m'))
        _ = (∑ m ∈ Finset.Icc 1 M, u m) ^ 2 := by
            simp_rw [mul_one]
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        _ = momentEN (unitCubeLebesgue k) f (2 ^ M - 1) ^ 2 := by rw [← hE_eq M]
        _ ≤ K ^ 2 := by
            have hnn := momentEN_nonneg (unitCubeLebesgue k) hf_nn (2 ^ M - 1)
            nlinarith [hK M]
    exact mul_le_mul_of_nonneg_left hsum_le hCvtp.le
  · push Not at hbdd
    have hE_mono : Monotone (fun M : ℕ ↦ momentEN (unitCubeLebesgue k) f (2 ^ M - 1)) := by
      intro M₁ M₂ hM
      refine momentEN_mono (unitCubeLebesgue k) hf_nn ?_
      have hpow : 2 ^ M₁ ≤ 2 ^ M₂ := Nat.pow_le_pow_right (by omega) hM
      omega
    have htend_E : Filter.Tendsto (fun M : ℕ ↦ momentEN (unitCubeLebesgue k) f (2 ^ M - 1))
        atTop atTop :=
      hE_mono.tendsto_atTop_atTop fun K ↦ let ⟨M, hM⟩ := hbdd K; ⟨M, hM.le⟩
    have hE_half := eventually_half_momentEN_le_of_dyadic_ratio hf_nn hC₀
      (by positivity : (0 : ℝ) < 1 / (2 * (k : ℝ))) hdyad_etp htend_E
    rw [satisfiesVTPAlong_def]
    refine ⟨tendsto_two_pow_sub_one, fun _ ↦ 0, 0, le_rfl, fun _ ↦ by simp, fun ε hε ↦ ?_⟩
    have htend_pow :
        Filter.Tendsto (fun M : ℕ ↦ C_vtp * (2 : ℝ) ^ (-δ * (M : ℝ))) atTop (𝓝 0) := by
      have hr : (2 : ℝ) ^ (-δ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hδ)
      have hgeo := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).const_mul C_vtp
      rw [mul_zero] at hgeo
      have heq : (fun M : ℕ ↦ C_vtp * (2 : ℝ) ^ (-δ * (M : ℝ))) =
          fun M : ℕ ↦ C_vtp * ((2 : ℝ) ^ (-δ)) ^ M := by
        ext M; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) M, ← Real.rpow_mul two_pos.le]
      rw [heq]; exact hgeo
    obtain ⟨M₀, hM₀⟩ :=
      ((tendsto_order.mp htend_pow).2 (ε / 8) (by positivity)).exists_forall_of_atTop
    let E₀ : ℝ := momentEN (unitCubeLebesgue k) f (2 ^ M₀ - 1)
    have hE_big : ∀ᶠ M in atTop,
        max 1 (Real.sqrt (8 * C_vtp * E₀ ^ 2 / ε)) ≤
          momentEN (unitCubeLebesgue k) f (2 ^ M - 1) :=
      htend_E.eventually (Filter.eventually_ge_atTop _)
    filter_upwards [hE_big, hE_half] with M hEM hEμ
    simp only [sub_zero]
    have hEM_nn : 0 ≤ momentEN (unitCubeLebesgue k) f (2 ^ M - 1) :=
      momentEN_nonneg (unitCubeLebesgue k) hf_nn _
    have hhead : C_vtp * E₀ ^ 2 ≤ (ε / 8) * momentEN (unitCubeLebesgue k) f (2 ^ M - 1) ^ 2 := by
      have hle : Real.sqrt (8 * C_vtp * E₀ ^ 2 / ε) ≤
          momentEN (unitCubeLebesgue k) f (2 ^ M - 1) :=
        le_trans (le_max_right _ _) hEM
      have hsq : Real.sqrt (8 * C_vtp * E₀ ^ 2 / ε) ^ 2 ≤
          momentEN (unitCubeLebesgue k) f (2 ^ M - 1) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (8 * C_vtp * E₀ ^ 2 / ε)]
      rw [Real.sq_sqrt (by positivity)] at hsq
      have hmul := (div_le_iff₀ hε).mp hsq
      linarith
    have hsplit_sum : ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc m M,
        u m * u m' * (2 : ℝ) ^ (-δ * (m' : ℝ)) ≤
        E₀ ^ 2 + (2 : ℝ) ^ (-δ * (M₀ : ℝ)) * momentEN (unitCubeLebesgue k) f (2 ^ M - 1) ^ 2 := by
      have hterm : ∀ m ∈ Finset.Icc 1 M, ∀ m' ∈ Finset.Icc m M,
          u m * u m' * (2 : ℝ) ^ (-δ * (m' : ℝ)) ≤
            (if m' ≤ M₀ then u m * u m' else 0) +
              (2 : ℝ) ^ (-δ * (M₀ : ℝ)) * (u m * u m') := fun m _ m' _ ↦ by
        split_ifs with hle
        · have h1 : (2 : ℝ) ^ (-δ * (m' : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos one_le_two
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (Nat.cast_nonneg m'))
          have h2 : u m * u m' * (2 : ℝ) ^ (-δ * (m' : ℝ)) ≤ u m * u m' := by
            nlinarith [mul_nonneg (hu_nn m) (hu_nn m')]
          have h3 : 0 ≤ (2 : ℝ) ^ (-δ * (M₀ : ℝ)) * (u m * u m') :=
            mul_nonneg (by positivity) (mul_nonneg (hu_nn m) (hu_nn m'))
          linarith
        · push Not at hle
          rw [zero_add, mul_comm ((2 : ℝ) ^ (-δ * (M₀ : ℝ)))]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
            (mul_nonneg (hu_nn m) (hu_nn m'))
          have hM₀_le : (M₀ : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hle.le
          nlinarith
      have hpart1 : ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc m M,
          (if m' ≤ M₀ then u m * u m' else 0) ≤ E₀ ^ 2 := by
        have h1 : ∀ m ∈ Finset.Icc 1 M,
            ∑ m' ∈ Finset.Icc m M, (if m' ≤ M₀ then u m * u m' else 0) ≤
              if m ≤ M₀ then ∑ m' ∈ Finset.Icc 1 M₀, u m * u m' else 0 := fun m hm ↦ by
          split_ifs with hm0
          · rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              (fun _ _ _ ↦ mul_nonneg (hu_nn m) (hu_nn _))
            intro m' hm'; simp only [Finset.mem_filter, Finset.mem_Icc] at hm' ⊢
            exact ⟨le_trans (Finset.mem_Icc.mp hm).1 hm'.1.1, hm'.2⟩
          · refine le_of_eq (Finset.sum_eq_zero fun m' hm' ↦ ?_)
            have : ¬ m' ≤ M₀ := by have := (Finset.mem_Icc.mp hm').1; omega
            simp [this]
        calc ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc m M, (if m' ≤ M₀ then u m * u m' else 0)
            ≤ ∑ m ∈ Finset.Icc 1 M,
                (if m ≤ M₀ then ∑ m' ∈ Finset.Icc 1 M₀, u m * u m' else 0) := Finset.sum_le_sum h1
          _ = ∑ m ∈ (Finset.Icc 1 M).filter (· ≤ M₀), ∑ m' ∈ Finset.Icc 1 M₀, u m * u m' := by
              rw [← Finset.sum_filter]
          _ ≤ ∑ m ∈ Finset.Icc 1 M₀, ∑ m' ∈ Finset.Icc 1 M₀, u m * u m' := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_
                (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hu_nn _) (hu_nn _))
              intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
              exact ⟨hm.1.1, hm.2⟩
          _ = E₀ ^ 2 := by
              dsimp only [E₀]; rw [hE_eq M₀, sq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      have hpart2 : ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc m M,
          (2 : ℝ) ^ (-δ * (M₀ : ℝ)) * (u m * u m') ≤
          (2 : ℝ) ^ (-δ * (M₀ : ℝ)) * momentEN (unitCubeLebesgue k) f (2 ^ M - 1) ^ 2 := by
        have hpull : ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc m M,
            (2 : ℝ) ^ (-δ * (M₀ : ℝ)) * (u m * u m') =
            (2 : ℝ) ^ (-δ * (M₀ : ℝ)) *
              ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc m M, u m * u m' := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        rw [hpull]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc m M, u m * u m'
            ≤ ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc 1 M, u m * u m' :=
              Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc_left (Finset.mem_Icc.mp hm).1)
                fun _ _ _ ↦ mul_nonneg (hu_nn _) (hu_nn _)
          _ = momentEN (unitCubeLebesgue k) f (2 ^ M - 1) ^ 2 := by
              rw [hE_eq M, sq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      calc ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc m M,
            u m * u m' * (2 : ℝ) ^ (-δ * (m' : ℝ))
          ≤ ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc m M,
              ((if m' ≤ M₀ then u m * u m' else 0) +
                (2 : ℝ) ^ (-δ * (M₀ : ℝ)) * (u m * u m')) :=
            Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun m' hm' ↦ hterm m hm m' hm'
        _ = (∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc m M,
              if m' ≤ M₀ then u m * u m' else 0) +
            ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc m M,
              (2 : ℝ) ^ (-δ * (M₀ : ℝ)) * (u m * u m') := by simp_rw [Finset.sum_add_distrib]
        _ ≤ E₀ ^ 2 +
            (2 : ℝ) ^ (-δ * (M₀ : ℝ)) * momentEN (unitCubeLebesgue k) f (2 ^ M - 1) ^ 2 :=
            add_le_add hpart1 hpart2
    have htail : C_vtp * (2 : ℝ) ^ (-δ * (M₀ : ℝ)) ≤ ε / 8 := (hM₀ M₀ le_rfl).le
    have hsq : momentEN (unitCubeLebesgue k) f (2 ^ M - 1) ^ 2 ≤
        4 * momentEN μ f (2 ^ M - 1) ^ 2 := by nlinarith
    calc |momentVN μ f (2 ^ M - 1) - momentVN (unitCubeLebesgue k) f (2 ^ M - 1)|
        ≤ C_vtp * ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc m M,
            u m * u m' * (2 : ℝ) ^ (-δ * (m' : ℝ)) := hV_dyad M
      _ ≤ C_vtp * (E₀ ^ 2 + (2 : ℝ) ^ (-δ * (M₀ : ℝ)) *
            momentEN (unitCubeLebesgue k) f (2 ^ M - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hsplit_sum hCvtp.le
      _ = C_vtp * E₀ ^ 2 + (C_vtp * (2 : ℝ) ^ (-δ * (M₀ : ℝ))) *
            momentEN (unitCubeLebesgue k) f (2 ^ M - 1) ^ 2 := by ring
      _ ≤ (ε / 8) * momentEN (unitCubeLebesgue k) f (2 ^ M - 1) ^ 2 +
            (ε / 8) * momentEN (unitCubeLebesgue k) f (2 ^ M - 1) ^ 2 := by gcongr
      _ = (ε / 4) * momentEN (unitCubeLebesgue k) f (2 ^ M - 1) ^ 2 := by ring
      _ ≤ ε * momentEN μ f (2 ^ M - 1) ^ 2 := by nlinarith

/-- Corollary of `variance_transference_principle`: `SatisfiesVTP μ (admissibleFunc w y I d)`. -/
theorem satisfiesVTP_admissibleFunc {k : ℕ} (hk : 1 ≤ k)
    (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0)
    {s τ c₁ C₂ c_d : ℝ} (hs_gt : (k : ℝ) - ((k : ℝ) - 1) / ((k : ℝ) + 1) < s)
    (hs_lt : s < fourierL1Dim μ) (hτ_pos : 0 < τ)
    (hτ_small : (3 * (k : ℝ) + 5) * τ <
      ((k : ℝ) - 1) / (k : ℝ) - ((k : ℝ) - s) * (1 + 1 / (k : ℝ)))
    (hc₁ : 0 < c₁) (hC₂ : 0 < C₂) (hc_d : 0 < c_d)
    {w : ℝ → ℝ} (hw_smooth : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w)
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_int : 0 < ∫ t : ℝ, w t) (y : Fin k → ℝ)
    {ι : Type*} (I : ℕ → Finset ι) (d : ℕ → ι → Fin k → ℝ) (fd : ℕ → ℝ)
    (hfd_lb : ∀ (m : ℕ), 1 ≤ m → c_d * (2 : ℝ) ^ (-(1 + (1 + τ) / (k : ℝ)) * (m : ℝ)) ≤ fd m)
    (hfd_ub : ∀ (m : ℕ), 1 ≤ m → fd m ≤ 1 / 2)
    (hd_lb : ∀ (m : ℕ), 1 ≤ m → ∀ i ∈ I m, ∀ j : Fin k,
      c₁ * (2 : ℝ) ^ (-τ * (m : ℝ)) * fd m ≤ d m i j)
    (hd_ub : ∀ (m : ℕ), 1 ≤ m → ∀ i ∈ I m, ∀ j : Fin k,
      d m i j ≤ C₂ * (2 : ℝ) ^ (τ * (m : ℝ)) * fd m)
    (hd_vol : ∀ (m : ℕ), 1 ≤ m → ∃ V_m : ℝ, ∀ i ∈ I m, ∏ j : Fin k, d m i j = V_m) :
    SatisfiesVTP μ (admissibleFunc w y I d) :=
  (satisfiesVTP_def μ _).mpr ⟨fun M ↦ 2 ^ M - 1,
    variance_transference_principle hk μ hμ_supp hs_gt hs_lt hτ_pos hτ_small hc₁ hC₂ hc_d
      hw_smooth hw_supp hw_nonneg hw_int y I d fd hfd_lb hfd_ub hd_lb hd_ub hd_vol⟩

/-- **Variance Transference Principle (Theorem 4.1 `\label{thm: VTP}`, existential small-$\tau$
threshold form)**: for every $k \ge 1$ and Borel probability measure $\mu$ supported on
$[0, 1]^k$ satisfying `\eqref{MainAssumption}`, $\dim_{\ell^1}(\mu) > k - \frac{k-1}{k+1}$,
there exists $\tau_0 > 0$ depending only on $k$ and $\mu$ such that every admissible function
system with parameter $\tau \in (0, \tau_0)$ satisfies VTP along $N_M = 2^M - 1$ (with no
external `SatisfiesETP` hypothesis). -/
theorem variance_transference_principle_exists_tau {k : ℕ} (hk : 1 ≤ k)
    (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0)
    (hdim : (k : ℝ) - ((k : ℝ) - 1) / ((k : ℝ) + 1) < fourierL1Dim μ) :
    ∃ τ₀ > (0 : ℝ), ∀ (τ : ℝ), 0 < τ → τ < τ₀ →
      ∀ {ι : Type*} (c₁ C₂ c_d : ℝ), 0 < c₁ → 0 < C₂ → 0 < c_d →
        ∀ (w : ℝ → ℝ), ContDiff ℝ ∞ w → HasCompactSupport w →
          (∀ x, 0 ≤ w x) → (0 < ∫ t : ℝ, w t) →
          ∀ (y : Fin k → ℝ) (I : ℕ → Finset ι) (d : ℕ → ι → Fin k → ℝ) (fd : ℕ → ℝ),
            (∀ (m : ℕ), 1 ≤ m → c_d * (2 : ℝ) ^ (-(1 + (1 + τ) / (k : ℝ)) * (m : ℝ)) ≤ fd m) →
            (∀ (m : ℕ), 1 ≤ m → fd m ≤ 1 / 2) →
            (∀ (m : ℕ), 1 ≤ m → ∀ i ∈ I m, ∀ j : Fin k,
              c₁ * (2 : ℝ) ^ (-τ * (m : ℝ)) * fd m ≤ d m i j) →
            (∀ (m : ℕ), 1 ≤ m → ∀ i ∈ I m, ∀ j : Fin k,
              d m i j ≤ C₂ * (2 : ℝ) ^ (τ * (m : ℝ)) * fd m) →
            (∀ (m : ℕ), 1 ≤ m → ∃ V_m : ℝ, ∀ i ∈ I m, ∏ j : Fin k, d m i j = V_m) →
            SatisfiesVTPAlong μ (admissibleFunc w y I d) (fun M ↦ 2 ^ M - 1) ∧
              SatisfiesVTP μ (admissibleFunc w y I d) := by
  have hμ_pos : 0 < μ (Set.Icc (0 : Fin k → ℝ) 1) := by
    rw [(prob_compl_eq_zero_iff isClosed_Icc.measurableSet).mp hμ_supp]; exact zero_lt_one
  have hk2 : 2 ≤ k := by
    by_contra hlt; have hk1 : k = 1 := by omega
    subst hk1
    have hdim_le : fourierL1Dim μ ≤ (1 : ℝ) := by
      rw [fourierL1Dim_def]; simpa using fourierLtDim_le_dim zero_le_one μ hμ_pos
    norm_num at hdim; linarith
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  obtain ⟨s, hs_gt, hs_lt⟩ := exists_between hdim
  let γ : ℝ := ((k : ℝ) - 1) / (k : ℝ) - ((k : ℝ) - s) * (1 + 1 / (k : ℝ))
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    have h1 : ((k : ℝ) - s) < ((k : ℝ) - 1) / ((k : ℝ) + 1) := by linarith
    have h2 : ((k : ℝ) - s) * ((k : ℝ) + 1) < (k : ℝ) - 1 :=
      (lt_div_iff₀ (by linarith : (0 : ℝ) < (k : ℝ) + 1)).mp h1
    have hrew : ((k : ℝ) - 1) / (k : ℝ) - ((k : ℝ) - s) * (1 + 1 / (k : ℝ)) =
        (((k : ℝ) - 1) - ((k : ℝ) - s) * ((k : ℝ) + 1)) / (k : ℝ) := by field_simp [hk_pos.ne']
    rw [hrew]; exact div_pos (by linarith) hk_pos
  refine ⟨γ / (3 * (k : ℝ) + 5), div_pos hγ_pos (by linarith),
    fun τ hτ_pos hτ_lt {ι} c₁ C₂ c_d hc₁ hC₂ hc_d w hw_smooth hw_supp hw_nn hw_int y I d fd
      hfd_lb hfd_ub hd_lb hd_ub hd_vol ↦ ?_⟩
  have hτ_small : (3 * (k : ℝ) + 5) * τ < γ := by
    have h := (lt_div_iff₀ (by linarith : (0 : ℝ) < 3 * (k : ℝ) + 5)).mp hτ_lt; linarith
  have halong := variance_transference_principle hk μ hμ_supp hs_gt hs_lt hτ_pos hτ_small
    hc₁ hC₂ hc_d hw_smooth hw_supp hw_nn hw_int y I d fd hfd_lb hfd_ub hd_lb hd_ub hd_vol
  exact ⟨halong, (satisfiesVTP_def μ _).mpr ⟨fun M ↦ 2 ^ M - 1, halong⟩⟩

end Papers.arxiv_2412_12070
