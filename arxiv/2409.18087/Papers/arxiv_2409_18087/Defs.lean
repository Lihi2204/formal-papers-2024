module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas G. Underwood, Fabien Paillusson,
   "One and two sample Dvoretzky-Kiefer-Wolfowitz-Massart type inequalities for differing
   underlying distributions", arXiv:2409.18087, https://arxiv.org/abs/2409.18087. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Definitions and Basic API for Two-Sample DKWM-Type Inequalities

This module defines the one-sided Kolmogorov–Smirnov discrepancy `ksPos`, the piecewise and
smooth DKW–Massart bounding densities `mu1` and `mu2` (Notations 1 and 2 of Underwood–Paillusson,
arXiv:2409.18087), the two-dimensional integration domains `omega1` and `omega2`, the integral
lower bound `alpha3`, and the closed-form two-sample upper bounds `twoSampleBound1`, `alpha1`,
`twoSampleBound2`, and `alpha2` appearing in Propositions 2a and 2b.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2409_18087

/-! ### One-Sided Kolmogorov–Smirnov Discrepancy -/

/-- The one-sided Kolmogorov–Smirnov discrepancy $\sup_{t \in \mathbb{R}} (F_\mu(t) - F_\nu(t))$
between the cumulative distribution functions of two measures $\mu, \nu$ on $\mathbb{R}$. -/
def ksPos (μ ν : Measure ℝ) : ℝ :=
  sSup (Set.range fun t : ℝ ↦ cdf μ t - cdf ν t)

/-- Unfolding identity for `ksPos`. -/
lemma ksPos_def (μ ν : Measure ℝ) :
    ksPos μ ν = sSup (Set.range fun t : ℝ ↦ cdf μ t - cdf ν t) := by
  rfl

private lemma cdf_sub_le_one (μ ν : Measure ℝ) (t : ℝ) : cdf μ t - cdf ν t ≤ 1 := by
  linarith [cdf_le_one μ t, cdf_nonneg ν t]

private lemma bddAbove_range_cdf_sub (μ ν : Measure ℝ) :
    BddAbove (Set.range fun t : ℝ ↦ cdf μ t - cdf ν t) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact cdf_sub_le_one μ ν t

/-- Pointwise bound: $F_\mu(t) - F_\nu(t) \le \mathrm{ksPos}(\mu, \nu)$ for every $t$. -/
theorem cdf_sub_le_ksPos (μ ν : Measure ℝ) (t : ℝ) :
    cdf μ t - cdf ν t ≤ ksPos μ ν :=
  le_csSup (bddAbove_range_cdf_sub μ ν) ⟨t, rfl⟩

/-- Least-upper-bound characterization of `ksPos`. -/
theorem ksPos_le_iff {μ ν : Measure ℝ} {c : ℝ} :
    ksPos μ ν ≤ c ↔ ∀ t : ℝ, cdf μ t - cdf ν t ≤ c := by
  constructor
  · intro h t
    exact (cdf_sub_le_ksPos μ ν t).trans h
  · intro h
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    exact h t

/-- For any two measures $\mu, \nu$ on $\mathbb{R}$, `ksPos μ ν ≤ 1`. -/
theorem ksPos_le_one (μ ν : Measure ℝ) : ksPos μ ν ≤ 1 :=
  ksPos_le_iff.mpr (cdf_sub_le_one μ ν)

/-- For any two measures $\mu, \nu$ on $\mathbb{R}$, `0 ≤ ksPos μ ν` (taking $t \to +\infty$,
where `ProbabilityTheory.cdf` tends to $1$). -/
theorem ksPos_nonneg (μ ν : Measure ℝ) :
    0 ≤ ksPos μ ν := by
  have hlim : Tendsto (fun t : ℝ ↦ cdf μ t - cdf ν t) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_cdf_atTop μ).sub (tendsto_cdf_atTop ν)
  exact le_of_tendsto hlim (Eventually.of_forall fun t ↦ cdf_sub_le_ksPos μ ν t)

/-- `ksPos μ ν` is bounded above by the two-sided Kolmogorov–Smirnov distance. -/
theorem ksPos_le_kolmogorovSmirnovDist (μ ν : Measure ℝ) :
    ksPos μ ν ≤ kolmogorovSmirnovDist μ ν :=
  ksPos_le_iff.mpr fun t ↦ (le_abs_self _).trans (abs_cdf_sub_le_kolmogorovSmirnovDist μ ν t)

/-- Two-sided Kolmogorov–Smirnov distance equals the maximum of the two one-sided discrepancies. -/
theorem kolmogorovSmirnovDist_eq_max_ksPos (μ ν : Measure ℝ) :
    kolmogorovSmirnovDist μ ν = max (ksPos μ ν) (ksPos ν μ) := by
  apply le_antisymm
  · rw [kolmogorovSmirnovDist_le_iff]
    intro t
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h := (cdf_sub_le_ksPos ν μ t).trans (le_max_right (ksPos μ ν) (ksPos ν μ))
      linarith
    · exact (cdf_sub_le_ksPos μ ν t).trans (le_max_left (ksPos μ ν) (ksPos ν μ))
  · exact max_le (ksPos_le_kolmogorovSmirnovDist μ ν)
      (kolmogorovSmirnovDist_comm ν μ ▸ ksPos_le_kolmogorovSmirnovDist ν μ)

/-- Countable rational supremum representation of `ksPos` via right-continuity of `cdf`. -/
theorem ksPos_eq_sSup_rat (μ ν : Measure ℝ) :
    ksPos μ ν = sSup (Set.range fun q : ℚ ↦ cdf μ q - cdf ν q) := by
  have hbddQ : BddAbove (Set.range fun q : ℚ ↦ cdf μ q - cdf ν q) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact cdf_sub_le_one μ ν q
  apply le_antisymm
  · rw [ksPos_le_iff]
    intro t
    obtain ⟨u, _, hu_gt, hu_lim⟩ := exists_seq_strictAnti_tendsto t
    choose q hq1 hq2 using fun k ↦ exists_rat_btwn (hu_gt k)
    have hq_lim : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝[≥] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_lim
          (fun k ↦ (hq1 k).le) (fun k ↦ (hq2 k).le))
        (Eventually.of_forall fun k ↦ (hq1 k).le)
    have hμ_lim : Tendsto (fun k ↦ cdf μ (q k)) atTop (𝓝 (cdf μ t)) :=
      ((cdf μ).right_continuous t).tendsto.comp hq_lim
    have hν_lim : Tendsto (fun k ↦ cdf ν (q k)) atTop (𝓝 (cdf ν t)) :=
      ((cdf ν).right_continuous t).tendsto.comp hq_lim
    exact le_of_tendsto (hμ_lim.sub hν_lim)
      (Eventually.of_forall fun k ↦ le_csSup hbddQ ⟨q k, rfl⟩)
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    exact cdf_sub_le_ksPos μ ν q

/-- Measurability of $x \mapsto \mathrm{ksPos}(\hat{P}_x, \nu)$ on $\mathbb{R}^\kappa$. -/
theorem measurable_ksPos_empirical_right {κ : Type*} [Fintype κ] [Nonempty κ] (ν : Measure ℝ) :
    Measurable (fun x : κ → ℝ ↦
      ksPos (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) ν) := by
  simp_rw [ksPos_eq_sSup_rat, sSup_range]
  refine Measurable.iSup fun q : ℚ ↦ ?_
  exact (measurable_empiricalCdfOfFintype_apply (q : ℝ)).sub measurable_const

/-- Measurability of $x \mapsto \mathrm{ksPos}(\nu, \hat{P}_x)$ on $\mathbb{R}^\kappa$. -/
theorem measurable_ksPos_empirical_left {κ : Type*} [Fintype κ] [Nonempty κ] (ν : Measure ℝ) :
    Measurable (fun x : κ → ℝ ↦
      ksPos ν (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)) := by
  simp_rw [ksPos_eq_sSup_rat, sSup_range]
  refine Measurable.iSup fun q : ℚ ↦ ?_
  exact measurable_const.sub (measurable_empiricalCdfOfFintype_apply (q : ℝ))

/-- Agreement of `ksPos` on empirical measures with the explicit `empiricalCdfOfFintype`
supremum. -/
theorem ksPos_empirical_eq_sSup_empiricalCdf_sub_cdf {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) (Q : Measure ℝ) :
    ksPos (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q =
      sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t) := by
  rfl

/-! ### DKWM Bounding Densities, Integration Domains, and Closed-Form Bounds -/

/-- The useful-range threshold $c_n = \sqrt{\log 2 / (2n)}$ where $2 e^{-2 n c_n^2} = 1$. -/
def dkwmThreshold (n : ℕ) : ℝ :=
  Real.sqrt (Real.log 2 / (2 * (n : ℝ)))

/-- Unfolding identity for `dkwmThreshold`. -/
lemma dkwmThreshold_def (n : ℕ) :
    dkwmThreshold n = Real.sqrt (Real.log 2 / (2 * (n : ℝ))) := by
  rfl

/-- `dkwmThreshold n` is nonnegative for every $n$. -/
theorem dkwmThreshold_nonneg (n : ℕ) : 0 ≤ dkwmThreshold n :=
  Real.sqrt_nonneg _

/-- `dkwmThreshold n` is strictly positive for $n > 0$. -/
theorem dkwmThreshold_pos {n : ℕ} (hn : 0 < n) : 0 < dkwmThreshold n := by
  rw [dkwmThreshold_def]
  exact Real.sqrt_pos.mpr (div_pos (Real.log_pos one_lt_two) (by positivity))

/-- Square identity: $2 n \cdot (\mathrm{dkwmThreshold}(n))^2 = \log 2$ for $n > 0$. -/
theorem two_mul_nat_mul_dkwmThreshold_sq {n : ℕ} (hn : 0 < n) :
    2 * (n : ℝ) * (dkwmThreshold n) ^ 2 = Real.log 2 := by
  rw [dkwmThreshold_def, Real.sq_sqrt (div_nonneg (Real.log_nonneg one_le_two) (by positivity))]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

/-- The sum of thresholds $\sqrt{\log 2 / (2n)} + \sqrt{\log 2 / (2m)}$ equals
$\sqrt{\log(2)/2}(n^{-1/2} + m^{-1/2})$. -/
theorem dkwmThreshold_add_eq (n m : ℕ) :
    dkwmThreshold n + dkwmThreshold m =
      Real.sqrt (Real.log 2 / 2) * (((n : ℝ) ^ (-(1 / 2 : ℝ))) + ((m : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  have hterm : ∀ k : ℕ, dkwmThreshold k =
      Real.sqrt (Real.log 2 / 2) * ((k : ℝ) ^ (-(1 / 2 : ℝ))) := fun k ↦ by
    rw [dkwmThreshold_def, show Real.log 2 / (2 * (k : ℝ)) = (Real.log 2 / 2) * ((k : ℝ)⁻¹) by
        ring,
      Real.sqrt_mul (div_nonneg (Real.log_nonneg one_le_two) zero_le_two), Real.sqrt_inv,
      Real.rpow_neg (Nat.cast_nonneg k), ← Real.sqrt_eq_rpow]
  rw [hterm n, hterm m, mul_add]

/-- The piecewise bounding density $\mu_1(n, x)$ from Notation 1 (`1.tex:191-196`):
$\mu_1(n, x) = 8 n x e^{-2 n x^2}$ for $x \ge \sqrt{\log 2 / (2n)}$, and $0$ otherwise. -/
def mu1 (n : ℕ) (x : ℝ) : ℝ :=
  if dkwmThreshold n ≤ x then 8 * (n : ℝ) * x * Real.exp (-2 * (n : ℝ) * x ^ 2) else 0

/-- Unfolding identity for `mu1`. -/
lemma mu1_def (n : ℕ) (x : ℝ) :
    mu1 n x =
      if dkwmThreshold n ≤ x then 8 * (n : ℝ) * x * Real.exp (-2 * (n : ℝ) * x ^ 2) else 0 := by
  rfl

/-- `mu1 n x` is nonnegative everywhere. -/
theorem mu1_nonneg (n : ℕ) (x : ℝ) : 0 ≤ mu1 n x := by
  rw [mu1_def]
  split_ifs with h
  · have hx : 0 ≤ x := (dkwmThreshold_nonneg n).trans h
    positivity
  · exact le_rfl

/-- `mu1 n` vanishes for $x < \mathrm{dkwmThreshold}(n)$. -/
theorem mu1_eq_zero_of_lt {n : ℕ} {x : ℝ} (hx : x < dkwmThreshold n) : mu1 n x = 0 := by
  rw [mu1_def, ite_eq_right (not_le.mpr hx)]

/-- Measurability of `mu1 n`. -/
theorem measurable_mu1 (n : ℕ) : Measurable (mu1 n) := by
  unfold mu1
  refine Measurable.ite (measurableSet_Ici) ?_ measurable_const
  fun_prop

/-- The smooth bounding density $\mu_2(n, x) = 4 n x e^{-2 n x^2}$ from Notation 2 (`1.tex:294`). -/
def mu2 (n : ℕ) (x : ℝ) : ℝ :=
  4 * (n : ℝ) * x * Real.exp (-2 * (n : ℝ) * x ^ 2)

/-- Unfolding identity for `mu2`. -/
lemma mu2_def (n : ℕ) (x : ℝ) :
    mu2 n x = 4 * (n : ℝ) * x * Real.exp (-2 * (n : ℝ) * x ^ 2) := by
  rfl

/-- `mu2 n x` is nonnegative for $x \ge 0$. -/
theorem mu2_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ mu2 n x := by
  rw [mu2_def]
  positivity

/-- Continuity of `mu2 n`. -/
theorem continuous_mu2 (n : ℕ) : Continuous (mu2 n) := by
  unfold mu2
  fun_prop

/-- The two-dimensional integration triangle $\omega_1(z) = \{(x, y) : x \ge 0, y \ge 0,
x + y \le z\}$ used in Lemma 2 (`1.tex:209`). -/
def omega1 (z : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ z}

/-- Unfolding identity for `omega1`. -/
lemma omega1_def (z : ℝ) :
    omega1 z = {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ z} := by
  rfl

/-- The clipped integration region $\omega_2(n, m, z) = \{(x, y) : x \ge 0, y \ge 0, x + y \le z,
x \le z - \sqrt{\log 2 / (2m)}, y \le z - \sqrt{\log 2 / (2n)}\}$ used in Lemma 4 (`1.tex:316`). -/
def omega2 (n m : ℕ) (z : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ z ∧
    p.1 ≤ z - dkwmThreshold m ∧ p.2 ≤ z - dkwmThreshold n}

/-- Unfolding identity for `omega2`. -/
lemma omega2_def (n m : ℕ) (z : ℝ) :
    omega2 n m z =
      {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ z ∧
        p.1 ≤ z - dkwmThreshold m ∧ p.2 ≤ z - dkwmThreshold n} := by
  rfl

/-- Measurability of `omega1 z`. -/
theorem measurableSet_omega1 (z : ℝ) : MeasurableSet (omega1 z) := by
  rw [omega1_def]
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))

/-- Measurability of `omega2 n m z`. -/
theorem measurableSet_omega2 (n m : ℕ) (z : ℝ) : MeasurableSet (omega2 n m z) := by
  rw [omega2_def]
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_le (measurable_fst.add measurable_snd) measurable_const).inter
        ((measurableSet_le measurable_fst measurable_const).inter
          (measurableSet_le measurable_snd measurable_const))))

/-- The integral lower bound $\alpha_3(n, m, z) = \int_{\omega_2} \mu_2(n, x)\mu_2(m, y)\,dx\,dy$
defined in Lemma 4 (`1.tex:313-315`). -/
def alpha3 (n m : ℕ) (z : ℝ) : ℝ :=
  ∫ p in omega2 n m z, mu2 n p.1 * mu2 m p.2

/-- Unfolding identity for `alpha3`. -/
lemma alpha3_def (n m : ℕ) (z : ℝ) :
    alpha3 n m z = ∫ p in omega2 n m z, mu2 n p.1 * mu2 m p.2 := by
  rfl

/-- One half-summand of the closed-form upper bound in Proposition 2a (`1.tex:137-138`,
before adding the $n \leftrightarrow m$ swap). -/
def twoSampleBound1Term (n m : ℕ) (z : ℝ) : ℝ :=
  ((n : ℝ) / ((m : ℝ) + (n : ℝ))) * (2 : ℝ) ^ (1 - (m : ℝ) / (n : ℝ)) *
      Real.exp (-2 * (m : ℝ) * z * (z - Real.sqrt (Real.log 4 / (n : ℝ)))) +
    Real.sqrt (32 * Real.pi) * z *
      (((m : ℝ) * (n : ℝ)) / (((m : ℝ) + (n : ℝ)) ^ (3 / 2 : ℝ))) *
      Real.exp (-2 * (m : ℝ) * (n : ℝ) * z ^ 2 / ((m : ℝ) + (n : ℝ))) *
      TauCeti.Real.erf
        (Real.sqrt (2 * (m : ℝ) ^ 2 * z ^ 2 / ((m : ℝ) + (n : ℝ))) -
          Real.sqrt (((m : ℝ) + (n : ℝ)) * Real.log 2 / (n : ℝ)))

/-- Unfolding identity for `twoSampleBound1Term`. -/
lemma twoSampleBound1Term_def (n m : ℕ) (z : ℝ) :
    twoSampleBound1Term n m z =
      ((n : ℝ) / ((m : ℝ) + (n : ℝ))) * (2 : ℝ) ^ (1 - (m : ℝ) / (n : ℝ)) *
          Real.exp (-2 * (m : ℝ) * z * (z - Real.sqrt (Real.log 4 / (n : ℝ)))) +
        Real.sqrt (32 * Real.pi) * z *
          (((m : ℝ) * (n : ℝ)) / (((m : ℝ) + (n : ℝ)) ^ (3 / 2 : ℝ))) *
          Real.exp (-2 * (m : ℝ) * (n : ℝ) * z ^ 2 / ((m : ℝ) + (n : ℝ))) *
          TauCeti.Real.erf
            (Real.sqrt (2 * (m : ℝ) ^ 2 * z ^ 2 / ((m : ℝ) + (n : ℝ))) -
              Real.sqrt (((m : ℝ) + (n : ℝ)) * Real.log 2 / (n : ℝ))) := by
  rfl

/-- The full closed-form upper bound of Proposition 2a (`1.tex:137-138`), obtained by symmetrizing
`twoSampleBound1Term` in $(n, m)$. -/
def twoSampleBound1 (n m : ℕ) (z : ℝ) : ℝ :=
  twoSampleBound1Term n m z + twoSampleBound1Term m n z

/-- Unfolding identity for `twoSampleBound1`. -/
lemma twoSampleBound1_def (n m : ℕ) (z : ℝ) :
    twoSampleBound1 n m z = twoSampleBound1Term n m z + twoSampleBound1Term m n z := by
  rfl

/-- The equal-sample-size upper bound $\alpha_1(z)$ of Proposition 2a (`1.tex:143-145`). -/
def alpha1 (z : ℝ) : ℝ :=
  Real.exp (-4 * z * (z - Real.sqrt (Real.log 2))) +
    Real.sqrt (32 * Real.pi) * z * Real.exp (-2 * z ^ 2) *
      TauCeti.Real.erf (Real.sqrt 2 * (z - Real.sqrt (Real.log 2)))

/-- Unfolding identity for `alpha1`. -/
lemma alpha1_def (z : ℝ) :
    alpha1 z =
      Real.exp (-4 * z * (z - Real.sqrt (Real.log 2))) +
        Real.sqrt (32 * Real.pi) * z * Real.exp (-2 * z ^ 2) *
          TauCeti.Real.erf (Real.sqrt 2 * (z - Real.sqrt (Real.log 2))) := by
  rfl

/-- One half-summand inside the $\min\{1, \cdot\}$ upper bound of Proposition 2b
(`1.tex:155-157`, before adding the $n \leftrightarrow m$ swap). -/
def twoSampleBound2Term (n m : ℕ) (z : ℝ) : ℝ :=
  (1 + (n : ℝ) / ((m : ℝ) + (n : ℝ))) * (2 : ℝ) ^ (-(m : ℝ) / (n : ℝ)) *
      Real.exp (-2 * (m : ℝ) * z * (z - Real.sqrt (Real.log 4 / (n : ℝ)))) +
    Real.sqrt (8 * Real.pi) * z *
      (((m : ℝ) * (n : ℝ)) / (((m : ℝ) + (n : ℝ)) ^ (3 / 2 : ℝ))) *
      Real.exp (-2 * (m : ℝ) * (n : ℝ) * z ^ 2 / ((m : ℝ) + (n : ℝ))) *
      TauCeti.Real.erf
        (Real.sqrt (2 * (m : ℝ) ^ 2 * z ^ 2 / ((m : ℝ) + (n : ℝ))) -
          Real.sqrt (((m : ℝ) + (n : ℝ)) * Real.log 2 / (n : ℝ)))

/-- Unfolding identity for `twoSampleBound2Term`. -/
lemma twoSampleBound2Term_def (n m : ℕ) (z : ℝ) :
    twoSampleBound2Term n m z =
      (1 + (n : ℝ) / ((m : ℝ) + (n : ℝ))) * (2 : ℝ) ^ (-(m : ℝ) / (n : ℝ)) *
          Real.exp (-2 * (m : ℝ) * z * (z - Real.sqrt (Real.log 4 / (n : ℝ)))) +
        Real.sqrt (8 * Real.pi) * z *
          (((m : ℝ) * (n : ℝ)) / (((m : ℝ) + (n : ℝ)) ^ (3 / 2 : ℝ))) *
          Real.exp (-2 * (m : ℝ) * (n : ℝ) * z ^ 2 / ((m : ℝ) + (n : ℝ))) *
          TauCeti.Real.erf
            (Real.sqrt (2 * (m : ℝ) ^ 2 * z ^ 2 / ((m : ℝ) + (n : ℝ))) -
              Real.sqrt (((m : ℝ) + (n : ℝ)) * Real.log 2 / (n : ℝ))) := by
  rfl

/-- The full closed-form upper bound of Proposition 2b (`1.tex:155-157`). -/
def twoSampleBound2 (n m : ℕ) (z : ℝ) : ℝ :=
  min 1 (twoSampleBound2Term n m z + twoSampleBound2Term m n z)

/-- Unfolding identity for `twoSampleBound2`. -/
lemma twoSampleBound2_def (n m : ℕ) (z : ℝ) :
    twoSampleBound2 n m z = min 1 (twoSampleBound2Term n m z + twoSampleBound2Term m n z) := by
  rfl

/-- The equal-sample-size upper bound $\alpha_2(z)$ of Proposition 2b (`1.tex:162-164`). -/
def alpha2 (z : ℝ) : ℝ :=
  min 1 ((3 / 2 : ℝ) * Real.exp (-4 * z * (z - Real.sqrt (Real.log 2))) +
    Real.sqrt (8 * Real.pi) * z * Real.exp (-2 * z ^ 2) *
      TauCeti.Real.erf (Real.sqrt 2 * (z - Real.sqrt (Real.log 2))))

/-- Unfolding identity for `alpha2`. -/
lemma alpha2_def (z : ℝ) :
    alpha2 z =
      min 1 ((3 / 2 : ℝ) * Real.exp (-4 * z * (z - Real.sqrt (Real.log 2))) +
        Real.sqrt (8 * Real.pi) * z * Real.exp (-2 * z ^ 2) *
          TauCeti.Real.erf (Real.sqrt 2 * (z - Real.sqrt (Real.log 2)))) := by
  rfl

end Papers.arxiv_2409_18087
