module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx,
   "Dual-Polarized Beyond Diagonal RIS", arXiv:2412.16097 (v2),
   https://arxiv.org/abs/2412.16097. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16097.SystemModel
public import Papers.arxiv_2412_16097.RayleighMoments

/-!
# Rayleigh Fading Scaling Laws and BD-RIS Gain in Dual-Polarized RIS Systems

This module formalizes the expected received-power scaling laws $\bar{P}_R^{\mathrm{Single}}$ and
$\bar{P}_R^{\mathrm{Fully}}$ for single-connected (D-RIS) and fully-connected beyond-diagonal RIS
(BD-RIS) architectures under i.i.d. Rayleigh fading channels
$\tilde{\mathbf{h}}_R, \tilde{\mathbf{h}}_T \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$ across
uni-polarized, co-polarized, and cross-polarized configurations, together with the asymptotic BD-RIS
gain $G = \lim_{N \to \infty} \bar{P}_R^{\mathrm{Fully}} / \bar{P}_R^{\mathrm{Single}}$ from Nerini
and Clerckx, *Dual-Polarized Beyond Diagonal RIS* (`arXiv:2412.16097v2`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2412_16097.expectedSingleUniRayleigh`,
  `Papers.arxiv_2412_16097.expectedFullyUniRayleigh`,
  `Papers.arxiv_2412_16097.expectedSingleUniRayleigh_eq`,
  `Papers.arxiv_2412_16097.expectedFullyUniRayleigh_eq`, and
  `Papers.arxiv_2412_16097.tendsto_uniRayleighGain`: uni-polarized Rayleigh scaling laws and
  asymptotic BD-RIS gain $16 / \pi^2$.
- `Papers.arxiv_2412_16097.expectedSingleSameRayleigh`,
  `Papers.arxiv_2412_16097.expectedFullySameRayleigh`,
  `Papers.arxiv_2412_16097.expectedSingleSameRayleigh_eq`,
  `Papers.arxiv_2412_16097.expectedFullySameRayleigh_eq`, and
  `Papers.arxiv_2412_16097.tendsto_sameRayleighGain`: co-polarized Rayleigh scaling laws,
  monotonicity and boundary evaluations at $\chi = 0$ and $\chi = 1$, and asymptotic BD-RIS gain
  $16 / \pi^2$.
- `Papers.arxiv_2412_16097.expectedSingleOppositeRayleigh`,
  `Papers.arxiv_2412_16097.expectedFullyOppositeRayleigh`,
  `Papers.arxiv_2412_16097.expectedSingleOppositeRayleigh_eq`,
  `Papers.arxiv_2412_16097.expectedFullyOppositeRayleigh_eq`,
  `Papers.arxiv_2412_16097.rayleighOppositeGain`, and
  `Papers.arxiv_2412_16097.tendsto_oppositeRayleighGain`: cross-polarized Rayleigh scaling laws,
  asymptotic BD-RIS gain $G(\chi) = 4(1 + \chi)^2 / (\pi^2 \chi)$, strict antotonicity on $(0, 1]$,
  divergence as $\chi \to 0^+$, and comparison with the LoS gain `losOppositeGain`.
- `Papers.arxiv_2412_16097.exists_nondegenerate_rayleigh_gain_witness`: concrete non-degenerate
  witness at $N = 4$ and $\chi = 1 / 4$.

## Source correspondence

- Section III-A (`\label{sec:same-Rayleigh}`, lines 200–233): expected received powers and
  BD-RIS gain when Tx and
  Rx have the same polarization under Rayleigh fading.
- Section III-C (`\label{eq:single-oppo-ray}`, lines 245–269): expected received powers and
  BD-RIS gain when Tx and
  Rx have opposite polarizations under Rayleigh fading.
- Table I (`\label{tab}`, Rayleigh row) and Fig. 2: summary of Rayleigh
  scaling laws and BD-RIS gain comparison against LoS channels.

## Formalization Notes

None in the sections covered by this module.
-/

public section

namespace Papers.arxiv_2412_16097

open MeasureTheory

/-! ## Section 1: Uni-Polarized Rayleigh Scaling Laws and BD-RIS Gain -/

/-- Expected received power $\bar{P}_R^{\mathrm{Single}} = \mathbb{E}[P_R^{\mathrm{Single}}]$
of a single-connected RIS (D-RIS) in a uni-polarized system with i.i.d. Rayleigh fading. -/
noncomputable def expectedSingleUniRayleigh (N : ℕ) : ℝ :=
  ∫ p, singleReceivedPower p.1 p.2 ∂rayleighJointMeasure N

/-- Unfolding lemma for `expectedSingleUniRayleigh`. -/
theorem expectedSingleUniRayleigh_def (N : ℕ) :
    expectedSingleUniRayleigh N =
      ∫ p, singleReceivedPower p.1 p.2 ∂rayleighJointMeasure N := by
  rfl

/-- Expected received power $\bar{P}_R^{\mathrm{Fully}} = \mathbb{E}[P_R^{\mathrm{Fully}}]$
of a fully-connected BD-RIS in a uni-polarized system with i.i.d. Rayleigh fading. -/
noncomputable def expectedFullyUniRayleigh (N : ℕ) : ℝ :=
  ∫ p, fullyReceivedPower p.1 p.2 ∂rayleighJointMeasure N

/-- Unfolding lemma for `expectedFullyUniRayleigh`. -/
theorem expectedFullyUniRayleigh_def (N : ℕ) :
    expectedFullyUniRayleigh N =
      ∫ p, fullyReceivedPower p.1 p.2 ∂rayleighJointMeasure N := by
  rfl

/-- In a uni-polarized system with i.i.d. Rayleigh fading, the expected single-connected RIS
received power is $\bar{P}_R^{\mathrm{Single}} = N + N(N - 1)\frac{\pi^2}{16}$. -/
theorem expectedSingleUniRayleigh_eq (N : ℕ) :
    expectedSingleUniRayleigh N =
      (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * (Real.pi ^ 2 / 16) := by
  rw [expectedSingleUniRayleigh_def]
  simp_rw [singleReceivedPower_def]
  simpa using integral_sum_sq_norm_prod_rayleighJointMeasure (Finset.univ : Finset (Fin N))

/-- In a uni-polarized system with i.i.d. Rayleigh fading, the expected fully-connected BD-RIS
received power is $\bar{P}_R^{\mathrm{Fully}} = N^2$. -/
theorem expectedFullyUniRayleigh_eq (N : ℕ) :
    expectedFullyUniRayleigh N = (N : ℝ) ^ 2 := by
  rw [expectedFullyUniRayleigh_def, rayleighJointMeasure_def]
  simp_rw [fullyReceivedPower_def]
  rw [integral_prod_mul (fun h : Fin N → ℂ ↦ ∑ n : Fin N, ‖h n‖ ^ 2)
      (fun h : Fin N → ℂ ↦ ∑ n : Fin N, ‖h n‖ ^ 2),
    integral_sum_norm_sq_rayleighChannelMeasure]
  simp [sq]

private theorem tendsto_inv_natCast_atTop_zero :
    Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_const_div_atTop_nhds_zero_nat 1

/-- In a uni-polarized system with i.i.d. Rayleigh fading, the asymptotic BD-RIS gain over D-RIS
as $N \to \infty$ is $G = 16 / \pi^2$. -/
theorem tendsto_uniRayleighGain :
    Filter.Tendsto
      (fun N : ℕ ↦ expectedFullyUniRayleigh N / expectedSingleUniRayleigh N)
      Filter.atTop (nhds (16 / Real.pi ^ 2)) := by
  have hden : Filter.Tendsto
      (fun N : ℕ ↦ Real.pi ^ 2 / 16 + (1 - Real.pi ^ 2 / 16) * ((1 : ℝ) / (N : ℝ)))
      Filter.atTop (nhds (Real.pi ^ 2 / 16 + (1 - Real.pi ^ 2 / 16) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_natCast_atTop_zero)
  rw [mul_zero, add_zero] at hden
  have hpi : Real.pi ^ 2 / 16 ≠ 0 := by positivity
  have hquot := tendsto_const_nhds (x := (1 : ℝ)).div hden hpi
  have hlim : (1 : ℝ) / (Real.pi ^ 2 / 16) = 16 / Real.pi ^ 2 := by ring
  rw [hlim] at hquot
  refine hquot.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun N hN ↦ ?_⟩
  rw [expectedFullyUniRayleigh_eq, expectedSingleUniRayleigh_eq]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  calc
    (1 : ℝ) / (Real.pi ^ 2 / 16 + (1 - Real.pi ^ 2 / 16) * (1 / (N : ℝ))) =
        ((1 : ℝ) * (N : ℝ) ^ 2) /
          ((Real.pi ^ 2 / 16 + (1 - Real.pi ^ 2 / 16) * (1 / (N : ℝ))) * (N : ℝ) ^ 2) := by
      rw [mul_div_mul_right _ _ (pow_ne_zero 2 hNne)]
    _ = (N : ℝ) ^ 2 / ((N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * (Real.pi ^ 2 / 16)) := by
      congr 1
      · ring
      · field_simp [hNne]
        ring

/-! ## Section 2: Same Polarization at Tx and Rx with Rayleigh Channels -/

/-- Expected received power $\bar{P}_R^{\mathrm{Single}}$ of a single-connected RIS (D-RIS) in a
dual-polarized system where Tx and Rx share the same polarization `pol`, with inverse XPD $\chi$
and i.i.d. Rayleigh fading. -/
noncomputable def expectedSingleSameRayleigh (N : ℕ) (pol : Polarization) (χ : ℝ) : ℝ :=
  ∫ p, singleReceivedPower (polarizedChannel N pol χ p.1) (polarizedChannel N pol χ p.2)
    ∂rayleighJointMeasure N

/-- Unfolding lemma for `expectedSingleSameRayleigh`. -/
theorem expectedSingleSameRayleigh_def (N : ℕ) (pol : Polarization) (χ : ℝ) :
    expectedSingleSameRayleigh N pol χ =
      ∫ p, singleReceivedPower (polarizedChannel N pol χ p.1) (polarizedChannel N pol χ p.2)
        ∂rayleighJointMeasure N := by
  rfl

/-- Expected received power $\bar{P}_R^{\mathrm{Fully}}$ of a fully-connected BD-RIS in a
dual-polarized system where Tx and Rx share the same polarization `pol`, with inverse XPD $\chi$
and i.i.d. Rayleigh fading. -/
noncomputable def expectedFullySameRayleigh (N : ℕ) (pol : Polarization) (χ : ℝ) : ℝ :=
  ∫ p, fullyReceivedPower (polarizedChannel N pol χ p.1) (polarizedChannel N pol χ p.2)
    ∂rayleighJointMeasure N

/-- Unfolding lemma for `expectedFullySameRayleigh`. -/
theorem expectedFullySameRayleigh_def (N : ℕ) (pol : Polarization) (χ : ℝ) :
    expectedFullySameRayleigh N pol χ =
      ∫ p, fullyReceivedPower (polarizedChannel N pol χ p.1) (polarizedChannel N pol χ p.2)
        ∂rayleighJointMeasure N := by
  rfl

private theorem integral_sum_norm_sq_polarizedChannel_rayleigh {N : ℕ} (hN : Even N)
    (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ) :
    ∫ h, (∑ n : Fin N, ‖polarizedChannel N pol χ h n‖ ^ 2) ∂rayleighChannelMeasure N =
      (1 + χ) / 2 * (N : ℝ) := by
  simp_rw [sum_norm_sq_polarizedChannel pol hχ]
  have hint1 : Integrable
      (fun h : Fin N → ℂ ↦ ∑ n ∈ elementsOfPolarization N pol, ‖h n‖ ^ 2)
      (rayleighChannelMeasure N) :=
    integrable_finsetSum _ fun n _ ↦ integrable_norm_sq_eval_rayleighChannelMeasure n
  have hint2 : Integrable
      (fun h : Fin N → ℂ ↦ χ * ∑ n ∈ elementsOfPolarization N pol.opposite, ‖h n‖ ^ 2)
      (rayleighChannelMeasure N) :=
    (integrable_finsetSum _ fun n _ ↦
      integrable_norm_sq_eval_rayleighChannelMeasure n).const_mul χ
  rw [integral_add hint1 hint2, integral_const_mul,
    integral_sum_norm_sq_elementsOfPolarization_rayleighChannelMeasure hN pol,
    integral_sum_norm_sq_elementsOfPolarization_rayleighChannelMeasure hN pol.opposite]
  ring

/-- In a dual-polarized system where Tx and Rx share polarization `pol` and channels are i.i.d.
Rayleigh distributed, the expected single-connected RIS received power is
$\bar{P}_R^{\mathrm{Single}} =
\frac{1 + \chi^2}{2}(N + N(\frac{N}{2} - 1)\frac{\pi^2}{16}) + \frac{\pi^2 \chi}{32} N^2$. -/
theorem expectedSingleSameRayleigh_eq {N : ℕ} (hN : Even N) (pol : Polarization) {χ : ℝ}
    (hχ : 0 ≤ χ) :
    expectedSingleSameRayleigh N pol χ =
      (1 + χ ^ 2) / 2 * ((N : ℝ) + (N : ℝ) * ((N : ℝ) / 2 - 1) * (Real.pi ^ 2 / 16)) +
        Real.pi ^ 2 * χ / 32 * (N : ℝ) ^ 2 := by
  rw [expectedSingleSameRayleigh_def]
  set S := elementsOfPolarization N pol
  set T := elementsOfPolarization N pol.opposite
  have hexp : (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
      singleReceivedPower (polarizedChannel N pol χ p.1) (polarizedChannel N pol χ p.2)) =
      fun p ↦
        ((∑ n ∈ S, ‖p.1 n * p.2 n‖) ^ 2 +
          2 * χ * ((∑ n ∈ S, ‖p.1 n * p.2 n‖) * (∑ m ∈ T, ‖p.1 m * p.2 m‖))) +
        χ ^ 2 * (∑ m ∈ T, ‖p.1 m * p.2 m‖) ^ 2 := by
    funext p
    rw [singleReceivedPower_polarizedChannel_same pol hχ]
    ring
  have hintS : Integrable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
      (∑ n ∈ S, ‖p.1 n * p.2 n‖) ^ 2) (rayleighJointMeasure N) :=
    integrable_sum_sq_norm_prod_rayleighJointMeasure S
  have hintST : Integrable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
      2 * χ * ((∑ n ∈ S, ‖p.1 n * p.2 n‖) * (∑ m ∈ T, ‖p.1 m * p.2 m‖)))
      (rayleighJointMeasure N) :=
    (integrable_sum_mul_sum_rayleighJointMeasure S T).const_mul (2 * χ)
  have hintS_ST : Integrable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
      (∑ n ∈ S, ‖p.1 n * p.2 n‖) ^ 2 +
        2 * χ * ((∑ n ∈ S, ‖p.1 n * p.2 n‖) * (∑ m ∈ T, ‖p.1 m * p.2 m‖)))
      (rayleighJointMeasure N) :=
    hintS.add hintST
  have hintT : Integrable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
      χ ^ 2 * (∑ m ∈ T, ‖p.1 m * p.2 m‖) ^ 2) (rayleighJointMeasure N) :=
    (integrable_sum_sq_norm_prod_rayleighJointMeasure T).const_mul (χ ^ 2)
  rw [hexp, integral_add hintS_ST hintT, integral_add hintS hintST,
    integral_const_mul, integral_const_mul,
    integral_sum_sq_norm_prod_rayleighJointMeasure S,
    integral_sum_sq_norm_prod_rayleighJointMeasure T,
    integral_sum_mul_sum_disjoint_rayleighJointMeasure
      (disjoint_elementsOfPolarization_opposite N pol)]
  simp only [S, T, card_elementsOfPolarization N hN, cast_div_two_of_even hN]
  ring

/-- At $\chi = 0$, the co-polarized single-connected Rayleigh scaling law coincides with the
uni-polarized single-connected Rayleigh scaling law for an array of $N / 2$ elements. -/
theorem expectedSingleSameRayleigh_zero {N : ℕ} (hN : Even N) (pol : Polarization) :
    expectedSingleSameRayleigh N pol 0 = expectedSingleUniRayleigh (N / 2) := by
  rw [expectedSingleSameRayleigh_eq hN pol le_rfl, expectedSingleUniRayleigh_eq,
    cast_div_two_of_even hN]
  ring

/-- At $\chi = 1$, the co-polarized single-connected Rayleigh scaling law coincides with the
uni-polarized single-connected Rayleigh scaling law for an array of $N$ elements. -/
theorem expectedSingleSameRayleigh_one {N : ℕ} (hN : Even N) (pol : Polarization) :
    expectedSingleSameRayleigh N pol 1 = expectedSingleUniRayleigh N := by
  rw [expectedSingleSameRayleigh_eq hN pol zero_le_one, expectedSingleUniRayleigh_eq]
  ring

/-- The co-polarized single-connected Rayleigh expected received power
$\chi \mapsto \bar{P}_R^{\mathrm{Single}}(\chi)$ is monotone increasing on $[0, \infty)$. -/
theorem monotoneOn_expectedSingleSameRayleigh {N : ℕ} (hN : Even N) (pol : Polarization) :
    MonotoneOn (expectedSingleSameRayleigh N pol) (Set.Ici 0) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  rw [expectedSingleSameRayleigh_eq hN pol ha, expectedSingleSameRayleigh_eq hN pol hb]
  have hbase : 0 ≤ (N : ℝ) + (N : ℝ) * ((N : ℝ) / 2 - 1) * (Real.pi ^ 2 / 16) := by
    rcases hN with ⟨k, rfl⟩
    have hcast : ((k + k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
    rw [hcast]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · norm_num
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
      have hsub : 0 ≤ 2 * (k : ℝ) / 2 - 1 := by linarith
      positivity
  have hsq : a ^ 2 ≤ b ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg ha, abs_of_nonneg hb])
  have h1 : (1 + a ^ 2) / 2 * ((N : ℝ) + (N : ℝ) * ((N : ℝ) / 2 - 1) * (Real.pi ^ 2 / 16)) ≤
      (1 + b ^ 2) / 2 * ((N : ℝ) + (N : ℝ) * ((N : ℝ) / 2 - 1) * (Real.pi ^ 2 / 16)) :=
    mul_le_mul_of_nonneg_right (by linarith) hbase
  have h2 : Real.pi ^ 2 * a / 32 * (N : ℝ) ^ 2 ≤ Real.pi ^ 2 * b / 32 * (N : ℝ) ^ 2 := by
    gcongr
  exact add_le_add h1 h2

/-- In a dual-polarized system where Tx and Rx share polarization `pol` and channels are i.i.d.
Rayleigh distributed, the expected fully-connected BD-RIS received power is
$\bar{P}_R^{\mathrm{Fully}} = \frac{(1 + \chi)^2}{4} N^2$. -/
theorem expectedFullySameRayleigh_eq {N : ℕ} (hN : Even N) (pol : Polarization) {χ : ℝ}
    (hχ : 0 ≤ χ) :
    expectedFullySameRayleigh N pol χ = (1 + χ) ^ 2 / 4 * (N : ℝ) ^ 2 := by
  rw [expectedFullySameRayleigh_def, rayleighJointMeasure_def]
  simp_rw [fullyReceivedPower_def]
  rw [integral_prod_mul
      (fun h : Fin N → ℂ ↦ ∑ n : Fin N, ‖polarizedChannel N pol χ h n‖ ^ 2)
      (fun h : Fin N → ℂ ↦ ∑ n : Fin N, ‖polarizedChannel N pol χ h n‖ ^ 2),
    integral_sum_norm_sq_polarizedChannel_rayleigh hN pol hχ]
  ring

/-- At $\chi = 0$, the co-polarized fully-connected Rayleigh scaling law coincides with the
uni-polarized fully-connected Rayleigh scaling law for an array of $N / 2$ elements. -/
theorem expectedFullySameRayleigh_zero {N : ℕ} (hN : Even N) (pol : Polarization) :
    expectedFullySameRayleigh N pol 0 = expectedFullyUniRayleigh (N / 2) := by
  rw [expectedFullySameRayleigh_eq hN pol le_rfl, expectedFullyUniRayleigh_eq,
    cast_div_two_of_even hN]
  ring

/-- At $\chi = 1$, the co-polarized fully-connected Rayleigh scaling law coincides with the
uni-polarized fully-connected Rayleigh scaling law for an array of $N$ elements. -/
theorem expectedFullySameRayleigh_one {N : ℕ} (hN : Even N) (pol : Polarization) :
    expectedFullySameRayleigh N pol 1 = expectedFullyUniRayleigh N := by
  rw [expectedFullySameRayleigh_eq hN pol zero_le_one, expectedFullyUniRayleigh_eq]
  ring

/-- The co-polarized fully-connected Rayleigh expected received power
$\chi \mapsto \bar{P}_R^{\mathrm{Fully}}(\chi)$ is monotone increasing on $[0, \infty)$. -/
theorem monotoneOn_expectedFullySameRayleigh {N : ℕ} (hN : Even N) (pol : Polarization) :
    MonotoneOn (expectedFullySameRayleigh N pol) (Set.Ici 0) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  rw [expectedFullySameRayleigh_eq hN pol ha, expectedFullySameRayleigh_eq hN pol hb]
  have hsq : (1 + a) ^ 2 ≤ (1 + b) ^ 2 := by nlinarith
  have hN2 : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg (N : ℝ)
  nlinarith

/-- When Tx and Rx share the same polarization `pol` and channels are i.i.d. Rayleigh distributed,
the asymptotic BD-RIS gain over D-RIS as $N = 2M \to \infty$ is $G = 16 / \pi^2$, independently of
$\chi \ge 0$. -/
theorem tendsto_sameRayleighGain (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ) :
    Filter.Tendsto
      (fun M : ℕ ↦
        expectedFullySameRayleigh (2 * M) pol χ /
          expectedSingleSameRayleigh (2 * M) pol χ)
      Filter.atTop (nhds (16 / Real.pi ^ 2)) := by
  have hden : Filter.Tendsto
      (fun M : ℕ ↦
        (1 + χ) ^ 2 * (Real.pi ^ 2 / 16) +
          (1 + χ ^ 2) * (1 - Real.pi ^ 2 / 16) * ((1 : ℝ) / (M : ℝ)))
      Filter.atTop
      (nhds ((1 + χ) ^ 2 * (Real.pi ^ 2 / 16) +
        (1 + χ ^ 2) * (1 - Real.pi ^ 2 / 16) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_natCast_atTop_zero)
  rw [mul_zero, add_zero] at hden
  have h1χ : 0 < (1 + χ) ^ 2 := by positivity
  have hden_ne : (1 + χ) ^ 2 * (Real.pi ^ 2 / 16) ≠ 0 := by positivity
  have hquot := (tendsto_const_nhds (x := (1 + χ) ^ 2)).div hden hden_ne
  have hlim : (1 + χ) ^ 2 / ((1 + χ) ^ 2 * (Real.pi ^ 2 / 16)) = 16 / Real.pi ^ 2 := by
    field_simp [ne_of_gt h1χ]
  rw [hlim] at hquot
  refine hquot.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun M hM ↦ ?_⟩
  have hEven : Even (2 * M) := even_two_mul M
  rw [expectedFullySameRayleigh_eq hEven pol hχ, expectedSingleSameRayleigh_eq hEven pol hχ]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hM
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hcast : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
  rw [hcast]
  calc
    (1 + χ) ^ 2 /
        ((1 + χ) ^ 2 * (Real.pi ^ 2 / 16) +
          (1 + χ ^ 2) * (1 - Real.pi ^ 2 / 16) * (1 / (M : ℝ))) =
      ((1 + χ) ^ 2 * (M : ℝ) ^ 2) /
        (((1 + χ) ^ 2 * (Real.pi ^ 2 / 16) +
          (1 + χ ^ 2) * (1 - Real.pi ^ 2 / 16) * (1 / (M : ℝ))) * (M : ℝ) ^ 2) := by
      rw [mul_div_mul_right _ _ (pow_ne_zero 2 hMne)]
    _ = (1 + χ) ^ 2 / 4 * (2 * (M : ℝ)) ^ 2 /
        ((1 + χ ^ 2) / 2 *
          (2 * (M : ℝ) + 2 * (M : ℝ) * (2 * (M : ℝ) / 2 - 1) * (Real.pi ^ 2 / 16)) +
          Real.pi ^ 2 * χ / 32 * (2 * (M : ℝ)) ^ 2) := by
      congr 1
      · ring
      · field_simp [hMne]
        ring

/-! ## Section 3: Opposite Polarization at Tx and Rx with Rayleigh Channels -/

/-- Expected received power $\bar{P}_R^{\mathrm{Single}}$ of a single-connected RIS (D-RIS) in a
dual-polarized system with Rx polarization `polR`, Tx polarization `polT`, inverse XPD $\chi$,
and i.i.d. Rayleigh fading. -/
noncomputable def expectedSingleOppositeRayleigh (N : ℕ) (polR polT : Polarization) (χ : ℝ) : ℝ :=
  ∫ p, singleReceivedPower (polarizedChannel N polR χ p.1) (polarizedChannel N polT χ p.2)
    ∂rayleighJointMeasure N

/-- Unfolding lemma for `expectedSingleOppositeRayleigh`. -/
theorem expectedSingleOppositeRayleigh_def (N : ℕ) (polR polT : Polarization) (χ : ℝ) :
    expectedSingleOppositeRayleigh N polR polT χ =
      ∫ p, singleReceivedPower (polarizedChannel N polR χ p.1) (polarizedChannel N polT χ p.2)
        ∂rayleighJointMeasure N := by
  rfl

/-- Expected received power $\bar{P}_R^{\mathrm{Fully}}$ of a fully-connected BD-RIS in a
dual-polarized system with Rx polarization `polR`, Tx polarization `polT`, inverse XPD $\chi$,
and i.i.d. Rayleigh fading. -/
noncomputable def expectedFullyOppositeRayleigh (N : ℕ) (polR polT : Polarization) (χ : ℝ) : ℝ :=
  ∫ p, fullyReceivedPower (polarizedChannel N polR χ p.1) (polarizedChannel N polT χ p.2)
    ∂rayleighJointMeasure N

/-- Unfolding lemma for `expectedFullyOppositeRayleigh`. -/
theorem expectedFullyOppositeRayleigh_def (N : ℕ) (polR polT : Polarization) (χ : ℝ) :
    expectedFullyOppositeRayleigh N polR polT χ =
      ∫ p, fullyReceivedPower (polarizedChannel N polR χ p.1) (polarizedChannel N polT χ p.2)
        ∂rayleighJointMeasure N := by
  rfl

/-- In a dual-polarized system where Tx and Rx have opposite polarizations and channels are i.i.d.
Rayleigh distributed, the expected single-connected RIS received power is
$\bar{P}_R^{\mathrm{Single}} = \chi\left(N + N(N - 1)\frac{\pi^2}{16}\right)$. -/
theorem expectedSingleOppositeRayleigh_eq (N : ℕ) {polR polT : Polarization}
    (hpol : polR = polT.opposite) {χ : ℝ} (hχ : 0 ≤ χ) :
    expectedSingleOppositeRayleigh N polR polT χ =
      χ * ((N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * (Real.pi ^ 2 / 16)) := by
  rw [expectedSingleOppositeRayleigh_def]
  simp_rw [singleReceivedPower_polarizedChannel_opposite hpol hχ]
  rw [integral_const_mul, ← expectedSingleUniRayleigh_def, expectedSingleUniRayleigh_eq]

/-- At $\chi = 0$, the cross-polarized single-connected Rayleigh expected received power
vanishes. -/
theorem expectedSingleOppositeRayleigh_zero (N : ℕ) {polR polT : Polarization}
    (hpol : polR = polT.opposite) :
    expectedSingleOppositeRayleigh N polR polT 0 = 0 := by
  rw [expectedSingleOppositeRayleigh_eq N hpol le_rfl, zero_mul]

/-- At $\chi = 1$, the cross-polarized single-connected Rayleigh expected received power equals
the uni-polarized single-connected Rayleigh expected received power. -/
theorem expectedSingleOppositeRayleigh_one (N : ℕ) {polR polT : Polarization}
    (hpol : polR = polT.opposite) :
    expectedSingleOppositeRayleigh N polR polT 1 = expectedSingleUniRayleigh N := by
  rw [expectedSingleOppositeRayleigh_eq N hpol zero_le_one, one_mul,
    expectedSingleUniRayleigh_eq]

/-- The cross-polarized single-connected Rayleigh expected received power
$\chi \mapsto \bar{P}_R^{\mathrm{Single}}(\chi)$ is monotone increasing on $[0, \infty)$. -/
theorem monotoneOn_expectedSingleOppositeRayleigh (N : ℕ) {polR polT : Polarization}
    (hpol : polR = polT.opposite) :
    MonotoneOn (expectedSingleOppositeRayleigh N polR polT) (Set.Ici 0) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  rw [expectedSingleOppositeRayleigh_eq N hpol ha, expectedSingleOppositeRayleigh_eq N hpol hb,
    ← expectedSingleUniRayleigh_eq]
  have huni : 0 ≤ expectedSingleUniRayleigh N := by
    rw [expectedSingleUniRayleigh_def]
    exact integral_nonneg fun p ↦ singleReceivedPower_nonneg p.1 p.2
  exact mul_le_mul_of_nonneg_right hab huni

/-- In a dual-polarized system where Tx and Rx have opposite polarizations and channels are i.i.d.
Rayleigh distributed, the expected fully-connected BD-RIS received power is
$\bar{P}_R^{\mathrm{Fully}} = \frac{(1 + \chi)^2}{4} N^2$. -/
theorem expectedFullyOppositeRayleigh_eq {N : ℕ} (hN : Even N) {polR polT : Polarization}
    (hpol : polR = polT.opposite) {χ : ℝ} (hχ : 0 ≤ χ) :
    expectedFullyOppositeRayleigh N polR polT χ = (1 + χ) ^ 2 / 4 * (N : ℝ) ^ 2 := by
  subst hpol
  rw [expectedFullyOppositeRayleigh_def, rayleighJointMeasure_def]
  simp_rw [fullyReceivedPower_def]
  rw [integral_prod_mul
      (fun h : Fin N → ℂ ↦ ∑ n : Fin N, ‖polarizedChannel N polT.opposite χ h n‖ ^ 2)
      (fun h : Fin N → ℂ ↦ ∑ n : Fin N, ‖polarizedChannel N polT χ h n‖ ^ 2),
    integral_sum_norm_sq_polarizedChannel_rayleigh hN polT.opposite hχ,
    integral_sum_norm_sq_polarizedChannel_rayleigh hN polT hχ]
  ring

/-- The asymptotic BD-RIS over D-RIS expected received-power gain
$G(\chi) = \frac{4(1 + \chi)^2}{\pi^2 \chi}$ under opposite Tx and Rx polarizations and Rayleigh
fading channels. -/
noncomputable def rayleighOppositeGain (χ : ℝ) : ℝ :=
  4 * (1 + χ) ^ 2 / (Real.pi ^ 2 * χ)

/-- Unfolding lemma for `rayleighOppositeGain`. -/
theorem rayleighOppositeGain_def (χ : ℝ) :
    rayleighOppositeGain χ = 4 * (1 + χ) ^ 2 / (Real.pi ^ 2 * χ) := by
  rfl

/-- The Rayleigh opposite-polarization BD-RIS gain equals $\frac{16}{\pi^2}$ times the LoS
opposite-polarization BD-RIS gain `losOppositeGain χ`. -/
theorem rayleighOppositeGain_eq_mul_losOppositeGain (χ : ℝ) :
    rayleighOppositeGain χ = (16 / Real.pi ^ 2) * losOppositeGain χ := by
  rw [rayleighOppositeGain_def, losOppositeGain_def]
  ring

/-- When Tx and Rx have opposite polarizations and channels are i.i.d. Rayleigh distributed, the
ratio of expected fully-connected BD-RIS received power to expected single-connected D-RIS received
power converges to `rayleighOppositeGain χ` as $N = 2M \to \infty$ for all $\chi > 0$. -/
theorem tendsto_oppositeRayleighGain {polR polT : Polarization} (hpol : polR = polT.opposite)
    {χ : ℝ} (hχ : 0 < χ) :
    Filter.Tendsto
      (fun M : ℕ ↦
        expectedFullyOppositeRayleigh (2 * M) polR polT χ /
          expectedSingleOppositeRayleigh (2 * M) polR polT χ)
      Filter.atTop (nhds (rayleighOppositeGain χ)) := by
  have hden : Filter.Tendsto
      (fun M : ℕ ↦
        χ * (Real.pi ^ 2 / 16) +
          χ * (1 - Real.pi ^ 2 / 16) * (1 / 2 * ((1 : ℝ) / (M : ℝ))))
      Filter.atTop
      (nhds (χ * (Real.pi ^ 2 / 16) +
        χ * (1 - Real.pi ^ 2 / 16) * (1 / 2 * 0))) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul tendsto_inv_natCast_atTop_zero))
  rw [mul_zero, mul_zero, add_zero] at hden
  have hden_ne : χ * (Real.pi ^ 2 / 16) ≠ 0 := by positivity
  have hquot := (tendsto_const_nhds (x := (1 + χ) ^ 2 / 4)).div hden hden_ne
  have hlim : ((1 + χ) ^ 2 / 4) / (χ * (Real.pi ^ 2 / 16)) = rayleighOppositeGain χ := by
    rw [rayleighOppositeGain_def]
    ring
  rw [hlim] at hquot
  refine hquot.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun M hM ↦ ?_⟩
  have hEven : Even (2 * M) := even_two_mul M
  rw [expectedFullyOppositeRayleigh_eq hEven hpol (le_of_lt hχ),
    expectedSingleOppositeRayleigh_eq (2 * M) hpol (le_of_lt hχ)]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hM
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hcast : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
  rw [hcast]
  calc
    ((1 + χ) ^ 2 / 4) /
        (χ * (Real.pi ^ 2 / 16) +
          χ * (1 - Real.pi ^ 2 / 16) * (1 / 2 * (1 / (M : ℝ)))) =
      ((1 + χ) ^ 2 / 4 * (2 * (M : ℝ)) ^ 2) /
        ((χ * (Real.pi ^ 2 / 16) +
          χ * (1 - Real.pi ^ 2 / 16) * (1 / 2 * (1 / (M : ℝ)))) * (2 * (M : ℝ)) ^ 2) := by
      have h2M : (2 * (M : ℝ)) ^ 2 ≠ 0 := by positivity
      rw [mul_div_mul_right _ _ h2M]
    _ = (1 + χ) ^ 2 / 4 * (2 * (M : ℝ)) ^ 2 /
        (χ * (2 * (M : ℝ) + 2 * (M : ℝ) * (2 * (M : ℝ) - 1) * (Real.pi ^ 2 / 16))) := by
      congr 1
      field_simp [hMne]
      ring

/-- At $\chi = 1$, the opposite-polarization Rayleigh BD-RIS gain equals $16 / \pi^2$. -/
@[simp]
theorem rayleighOppositeGain_one : rayleighOppositeGain 1 = 16 / Real.pi ^ 2 := by
  rw [rayleighOppositeGain_def]
  ring

/-- The opposite-polarization Rayleigh BD-RIS gain $G(\chi) = 4(1 + \chi)^2 / (\pi^2 \chi)$ is
strictly decreasing on $(0, 1]$. -/
theorem strictAntiOn_rayleighOppositeGain : StrictAntiOn rayleighOppositeGain (Set.Ioc 0 1) := by
  intro a ha b hb hab
  rw [rayleighOppositeGain_eq_mul_losOppositeGain, rayleighOppositeGain_eq_mul_losOppositeGain]
  exact mul_lt_mul_of_pos_left (strictAntiOn_losOppositeGain ha hb hab) (by positivity)

/-- As $\chi \to 0^+$, the opposite-polarization Rayleigh BD-RIS gain $G(\chi)$ tends to
$+\infty$. -/
theorem tendsto_rayleighOppositeGain_nhdsGT_zero :
    Filter.Tendsto rayleighOppositeGain (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have h := Filter.Tendsto.const_mul_atTop (r := 16 / Real.pi ^ 2) (by positivity)
    tendsto_losOppositeGain_nhdsGT_zero
  refine h.congr fun χ ↦ ?_
  exact (rayleighOppositeGain_eq_mul_losOppositeGain χ).symm

private theorem pi_lt_four : Real.pi < 4 := by
  have hne : Real.pi / 2 ≠ 2 := by
    intro h
    have hcos : Real.cos (Real.pi / 2) = Real.cos 2 := congrArg Real.cos h
    rw [Real.cos_pi_div_two] at hcos
    linarith [Real.cos_two_neg]
  have hlt : Real.pi / 2 < 2 := lt_of_le_of_ne Real.pi_div_two_le_two hne
  linarith

private theorem pi_sq_lt_sixteen : Real.pi ^ 2 < 16 := by
  nlinarith [pi_lt_four, Real.pi_pos]

/-- For every $\chi > 0$, the opposite-polarization BD-RIS gain under Rayleigh fading strictly
exceeds the opposite-polarization BD-RIS gain under LoS channels
($G_{\mathrm{LoS}}(\chi) < G_{\mathrm{Rayleigh}}(\chi)$). -/
theorem losOppositeGain_lt_rayleighOppositeGain {χ : ℝ} (hχ : 0 < χ) :
    losOppositeGain χ < rayleighOppositeGain χ := by
  rw [rayleighOppositeGain_eq_mul_losOppositeGain]
  have hlos : 0 < losOppositeGain χ := lt_of_lt_of_le zero_lt_one (one_le_losOppositeGain hχ)
  have h16 : 1 < 16 / Real.pi ^ 2 := (one_lt_div (by positivity)).mpr pi_sq_lt_sixteen
  calc
    losOppositeGain χ = 1 * losOppositeGain χ := (one_mul _).symm
    _ < (16 / Real.pi ^ 2) * losOppositeGain χ := mul_lt_mul_of_pos_right h16 hlos

/-- Unconditional non-degenerate dual-polarized Rayleigh gain witness at $N = 4$ and
$\chi = 1 / 4$: `expectedSingleOppositeRayleigh 4 .horizontal .vertical (1 / 4)` is strictly
less than `expectedFullyOppositeRayleigh 4 .horizontal .vertical (1 / 4)`, and the asymptotic
Rayleigh gain strictly exceeds the LoS gain at $\chi = 1 / 4$. -/
theorem exists_nondegenerate_rayleigh_gain_witness :
    expectedSingleOppositeRayleigh 4 .horizontal .vertical (1 / 4) <
        expectedFullyOppositeRayleigh 4 .horizontal .vertical (1 / 4) ∧
      losOppositeGain (1 / 4) < rayleighOppositeGain (1 / 4) := by
  have hpol : Polarization.horizontal = Polarization.vertical.opposite :=
    Polarization.opposite_vertical.symm
  have hEven : Even (4 : ℕ) := ⟨2, rfl⟩
  have hχ : (0 : ℝ) ≤ 1 / 4 := by norm_num
  rw [expectedSingleOppositeRayleigh_eq 4 hpol hχ,
    expectedFullyOppositeRayleigh_eq hEven hpol hχ]
  refine ⟨?_, losOppositeGain_lt_rayleighOppositeGain (by norm_num)⟩
  have hpi : Real.pi ^ 2 < 16 := pi_sq_lt_sixteen
  norm_num
  nlinarith

end Papers.arxiv_2412_16097
