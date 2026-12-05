module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hibatallah Alwazani, Anas Chaaban,
   "Disruptive RIS for Enhancing Key Generation and Secret Transmission in Low-Entropy
   Environments", arXiv:2409.15303 (v1), https://arxiv.org/abs/2409.15303. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_15303.SecretKeyRate
public import Papers.arxiv_2409_15303.SecrecyRate

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue

/-!
# Secret Transmission Optimization and End-to-End Non-Vacuity

This module formalizes the joint secret transmission optimization framework and end-to-end
physical non-vacuity of H. Alwazani and A. Chaaban (`arXiv:2409.15303v1`, Section VI and
Section VII), covering key-generation time allocation $T_{\mathrm{k}}$, RIS switching interval
$T_{\mathrm{s}}$, phase quantization resolution $Q$, repaired balance formulas and source
counterexamples, and a joint intended-domain RIS deployment witness. All results are proved
under standard Lean axioms.

## Main declarations

* `feasibleTkSet`, `isPowerOfTwoGeTwo`, `feasibleProtocolTriple`,
  `exists_optimal_Tk_Ts_on_feasible`, `exists_optimal_secrecyRate_Tk_Ts`,
  `secrecyRate_bddAbove_in_Q`: discrete protocol constraint sets, finite-domain attainment over
  $(T_{\mathrm{k}}, T_{\mathrm{s}})$, and uniform boundedness of `secrecyRate` across $Q$.
* `baseInfoRate`, `asymptoticInfoRate`, `asymptoticInfoRate_eq_log_mul`,
  `tendsto_ergodicOpportunisticRate_sub_asymptoticInfoRate`, `tkMismatchObjective`,
  `existsUnique_balance_and_max_min`, `repaired_numTk_iff`, `optimalTkLinear`,
  `paperRawOptimalTk`, `exists_nonlinearTk_balance_root`,
  `strictAntiOn_nonlinearInfoTerm`, `existsUnique_nonlinearTk_balance_and_max`,
  `optimalTkLinear_balances_rates`, `erratum4_optimalTk_missing_half_counterexample`:
  asymptotic information-rate decomposition, general min-max rate-balancing theorem, repaired
  nonlinear and linear $T_{\mathrm{k}}^*$ equations, and counterexample for the unhalved formula.
* `lemma4_optimalTs_eq_two`, `lemma4_optimalTs_eq_two_strict`, `lemma4_optimalTs_eq_two_nat`,
  `asymptoticInfoRate_strictAntiOn_Ts`, `effectiveSKR_antitoneOn_Ts`,
  `effectiveSKR_strictAntiOn_Ts`, `erratum5a_theoreticalSKR_not_antitone_Ts`,
  `erratum5b_lemma4_eskr_secrecyRate_counterexample`: repaired optimality of $T_{\mathrm{s}} = 2$
  for antitone component rates, component monotonicity at fixed match probability, and low-SNR
  counterexamples for both theoretical SKR and practical ESKR / secrecy rate.
* `balancedSecrecyRate`, `paperRawBalancedObjective`, `balancedSecrecyRate_eq`,
  `secrecyRate_paperRawOptimalTk_eq`, `paperRawBalancedObjective_lt_balancedSecrecyRate`,
  `balancedSecrecyRate_bounds`, `balancedSecrecyRate_strictMonoOn_keyRate`,
  `balancedSecrecyRate_max_iff_keyRate_max`, `exists_optimal_Q_bdd`,
  `exists_optimal_Q_of_tendsto_zero`: repaired balanced secrecy-rate reduction, equivalence with
  ESKR maximization over $Q$, and optimal quantization attainment.
* `ris_system_joint_nonvacuity`: concrete correlated multi-element RIS deployment on a single
  canonical probability space simultaneously witnessing positive-definite channel and estimation
  covariances, positive theoretical SKR and secrecy leakage, positive practical ESKR, zero
  keyless wiretap secrecy rate when Eve's direct link dominates Bob's, and strictly positive
  RIS key-based secrecy rate.

## Source correspondence

Mapping to `main.tex` (`arXiv:2409.15303v1`, Sections VI–VII):
* Section VI (`main.tex:1185–1196`), `(P1)` `\eqref{optimalP1}`–`\eqref{constraintlam1}`:
  `feasibleTkSet`, `isPowerOfTwoGeTwo`, `feasibleProtocolTriple`,
  `exists_optimal_Tk_Ts_on_feasible`, `exists_optimal_secrecyRate_Tk_Ts`,
  `secrecyRate_bddAbove_in_Q`.
* Section VI.A (`main.tex:1197–1230`), `\eqref{tkprob1}`, `\eqref{tkprob12}`, `\eqref{numTk}`,
  `\eqref{optimalTk}`: `baseInfoRate`, `asymptoticInfoRate`, `tkMismatchObjective`,
  `existsUnique_balance_and_max_min`, `repaired_numTk_iff`, `optimalTkLinear`,
  `paperRawOptimalTk`, `exists_nonlinearTk_balance_root`,
  `existsUnique_nonlinearTk_balance_and_max`, `optimalTkLinear_balances_rates`.
* Section VI.B (`main.tex:1232–1259`), Lemma 4 `\label{lemmats}`: `lemma4_optimalTs_eq_two`,
  `lemma4_optimalTs_eq_two_strict`, `lemma4_optimalTs_eq_two_nat`,
  `asymptoticInfoRate_strictAntiOn_Ts`, `effectiveSKR_antitoneOn_Ts`.
* Section VI.C (`main.tex:1261–1268`), `main.tex:1265`: `balancedSecrecyRate`,
  `paperRawBalancedObjective`, `balancedSecrecyRate_eq`, `balancedSecrecyRate_bounds`,
  `balancedSecrecyRate_strictMonoOn_keyRate`, `balancedSecrecyRate_max_iff_keyRate_max`,
  `exists_optimal_Q_bdd`, `exists_optimal_Q_of_tendsto_zero`.
* Section VII & Section VIII (`main.tex:1364, 1399`): `ris_system_joint_nonvacuity`.

## Formalization Notes

4. **Missing factor of $1 / 2$ on $\bar{R}_{\mathrm{k}}$ in $T_{\mathrm{k}}^*$ and $Q^*$
   balance equations (`main.tex:1218, 1228, 1265`, `\eqref{numTk}`, `\eqref{optimalTk}`)**:
   Equating $\frac{T_{\mathrm{k}}}{2 T} \bar{R}_{\mathrm{k}}$ with
   $\frac{T - T_{\mathrm{k}}}{T} (\tilde{R}_{\mathrm{I}} +
   \log_2\log(T_{\mathrm{k}} / T_{\mathrm{s}}))$
   yields $(\bar{R}_{\mathrm{k}} / 2 + \tilde{R}_{\mathrm{I}}) T_{\mathrm{k}} +
   \log_2\log(T_{\mathrm{k}} / T_{\mathrm{s}})(T_{\mathrm{k}} - T) = T \tilde{R}_{\mathrm{I}}$
   (`repaired_numTk_iff`), linear approximation
   $\tilde{T}_{\mathrm{k}}^* = \frac{T \tilde{R}_{\mathrm{I}}}{\bar{R}_{\mathrm{k}} / 2 +
   \tilde{R}_{\mathrm{I}}} = \frac{2 T \tilde{R}_{\mathrm{I}}}{\bar{R}_{\mathrm{k}} +
   2 \tilde{R}_{\mathrm{I}}}$ (`optimalTkLinear`), and balanced secrecy rate
   $\frac{\bar{R}_{\mathrm{k}} R_{\mathrm{I}}}{\bar{R}_{\mathrm{k}} + 2 R_{\mathrm{I}}}$
   (`balancedSecrecyRate_eq`), whereas `\eqref{numTk}`, `\eqref{optimalTk}`, and line 1265 drop
   the factor $1 / 2$ on $\bar{R}_{\mathrm{k}}$ (`paperRawOptimalTk`,
   `paperRawBalancedObjective`), failing rate balance and achieving a strictly smaller secrecy
   rate for all positive parameters (`erratum4_optimalTk_missing_half_counterexample`,
   `paperRawBalancedObjective_lt_balancedSecrecyRate`).
5. **Non-monotonicity of SKR, ESKR, and secrecy rate in $T_{\mathrm{s}}$ at low pilot SNR
   (`main.tex:1234–1259`, Lemma 4 `\label{lemmats}`)**:
   When the pilot estimation noise variance $\bar{\sigma}^2(T_{\mathrm{s}}) =
   \frac{2 \sigma^2}{T_{\mathrm{s}} P}$ depends on $T_{\mathrm{s}}$, increasing $T_{\mathrm{s}}$
   improves channel estimation quality alongside reducing the probing rate $2 / T_{\mathrm{s}}$.
   Consequently, at low pilot SNR, neither the theoretical SKR lower bound
   (`erratum5a_theoreticalSKR_not_antitone_Ts`) nor the practical ESKR and overall `secrecyRate`
   under `matchProbApprox` (`erratum5b_lemma4_eskr_secrecyRate_counterexample`, where
   $T_{\mathrm{s}} = 2$ gives zero secrecy rate while $T_{\mathrm{s}} = 4$ gives strictly
   positive secrecy rate) is decreasing in $T_{\mathrm{s}}$. Optimality of $T_{\mathrm{s}} = 2$
   holds when both component rate schedules are antitone on $[2, T_{\mathrm{k}}]$
   (`lemma4_optimalTs_eq_two`, `lemma4_optimalTs_eq_two_nat`).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ComplexOrder ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2409_15303

/-! ### Discrete Protocol Feasibility Sets and Boundedness -/

section FeasibleSets

/-- Discrete feasible set $\{2, \dots, T\}$ for the key-generation duration $T_{\mathrm{k}}$. -/
def feasibleTkSet (T : ℕ) : Set ℕ :=
  {Tk | 2 ≤ Tk ∧ Tk ≤ T}

/-- Definitional unfolding of `feasibleTkSet`. -/
theorem feasibleTkSet_def (T : ℕ) :
    feasibleTkSet T = {Tk | 2 ≤ Tk ∧ Tk ≤ T} := by rfl

/-- Membership characterization for `feasibleTkSet`. -/
@[simp, grind =]
theorem mem_feasibleTkSet {T Tk : ℕ} :
    Tk ∈ feasibleTkSet T ↔ 2 ≤ Tk ∧ Tk ≤ T := Iff.rfl

/-- Predicate characterizing quantization resolutions $Q \in \{2^K \mid K \ge 1\}$. -/
def isPowerOfTwoGeTwo (Q : ℕ) : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ Q = 2 ^ K

/-- Definitional unfolding of `isPowerOfTwoGeTwo`. -/
theorem isPowerOfTwoGeTwo_def (Q : ℕ) :
    isPowerOfTwoGeTwo Q = ∃ K : ℕ, 1 ≤ K ∧ Q = 2 ^ K := by rfl

/-- Characterization of `isPowerOfTwoGeTwo`. -/
@[simp, grind =]
theorem isPowerOfTwoGeTwo_iff {Q : ℕ} :
    isPowerOfTwoGeTwo Q ↔ ∃ K : ℕ, 1 ≤ K ∧ Q = 2 ^ K := Iff.rfl

/-- Every valid power-of-two quantization resolution satisfies $2 \le Q$. -/
theorem two_le_of_isPowerOfTwoGeTwo {Q : ℕ} (hQ : isPowerOfTwoGeTwo Q) : 2 ≤ Q := by
  rcases hQ with ⟨K, hK, rfl⟩
  calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK

/-- Joint discrete feasibility predicate for the protocol parameter triple
$(T_{\mathrm{k}}, T_{\mathrm{s}}, Q)$ over a coherence frame of length $T$. -/
def feasibleProtocolTriple (T Tk Ts Q : ℕ) : Prop :=
  2 ≤ Tk ∧ Tk ≤ T ∧ 2 ≤ Ts ∧ Ts ≤ Tk ∧ (∃ K : ℕ, 1 ≤ K ∧ Q = 2 ^ K)

/-- Definitional unfolding of `feasibleProtocolTriple`. -/
theorem feasibleProtocolTriple_def (T Tk Ts Q : ℕ) :
    feasibleProtocolTriple T Tk Ts Q =
      (2 ≤ Tk ∧ Tk ≤ T ∧ 2 ≤ Ts ∧ Ts ≤ Tk ∧ (∃ K : ℕ, 1 ≤ K ∧ Q = 2 ^ K)) := by rfl

/-- Characterization of `feasibleProtocolTriple`. -/
@[simp, grind =]
theorem feasibleProtocolTriple_iff {T Tk Ts Q : ℕ} :
    feasibleProtocolTriple T Tk Ts Q ↔
      2 ≤ Tk ∧ Tk ≤ T ∧ 2 ≤ Ts ∧ Ts ≤ Tk ∧ (∃ K : ℕ, 1 ≤ K ∧ Q = 2 ^ K) := Iff.rfl

/-- Equivalence of `feasibleProtocolTriple` with `feasibleTkSet` and `isPowerOfTwoGeTwo`. -/
theorem feasibleProtocolTriple_iff_sets {T Tk Ts Q : ℕ} :
    feasibleProtocolTriple T Tk Ts Q ↔
      Tk ∈ feasibleTkSet T ∧ 2 ≤ Ts ∧ Ts ≤ Tk ∧ isPowerOfTwoGeTwo Q := by
  simp [feasibleProtocolTriple_iff, mem_feasibleTkSet, isPowerOfTwoGeTwo_iff, and_assoc]

/-- For every frame length $T \ge 2$ and real-valued objective `f : ℕ × ℕ → ℝ`, there exists an
optimal discrete time-allocation and switching pair $(T_{\mathrm{k}}^*, T_{\mathrm{s}}^*)$ on
$\{(T_{\mathrm{k}}, T_{\mathrm{s}}) \mid 2 \le T_{\mathrm{k}} \le T \land
2 \le T_{\mathrm{s}} \le T_{\mathrm{k}}\}$. -/
theorem exists_optimal_Tk_Ts_on_feasible {T : ℕ} (hT : 2 ≤ T) (f : ℕ × ℕ → ℝ) :
    ∃ pStar : ℕ × ℕ,
      (2 ≤ pStar.1 ∧ pStar.1 ≤ T ∧ 2 ≤ pStar.2 ∧ pStar.2 ≤ pStar.1) ∧
      ∀ p : ℕ × ℕ, (2 ≤ p.1 ∧ p.1 ≤ T ∧ 2 ≤ p.2 ∧ p.2 ≤ p.1) → f p ≤ f pStar := by
  let S : Finset (ℕ × ℕ) :=
    (Finset.Icc 2 T ×ˢ Finset.Icc 2 T).filter fun p ↦ p.2 ≤ p.1
  have hmem : ∀ p : ℕ × ℕ,
      p ∈ S ↔ 2 ≤ p.1 ∧ p.1 ≤ T ∧ 2 ≤ p.2 ∧ p.2 ≤ p.1 := fun p ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, _⟩⟩, h5⟩
      exact ⟨h1, h2, h3, h5⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, ⟨h3, le_trans h4 h2⟩⟩, h4⟩
  have hne : S.Nonempty := ⟨(2, 2), (hmem (2, 2)).mpr ⟨le_rfl, hT, le_rfl, le_rfl⟩⟩
  obtain ⟨pStar, hpStar_mem, hpStar_max⟩ := Finset.exists_max_image S f hne
  exact ⟨pStar, (hmem pStar).mp hpStar_mem, fun p hp ↦ hpStar_max p ((hmem p).mpr hp)⟩

/-- Finite-domain attainment of an optimal $(T_{\mathrm{k}}^*, T_{\mathrm{s}}^*)$ pair maximizing
`secrecyRate` for any frame length $T \ge 2$, key-rate schedule `Rk`, and information-rate
schedule `RI`. -/
theorem exists_optimal_secrecyRate_Tk_Ts {T : ℕ} (hT : 2 ≤ T)
    (Rk RI : ℕ → ℕ → ℝ) :
    ∃ TkStar TsStar : ℕ,
      2 ≤ TkStar ∧ TkStar ≤ T ∧ 2 ≤ TsStar ∧ TsStar ≤ TkStar ∧
      ∀ Tk Ts : ℕ, 2 ≤ Tk → Tk ≤ T → 2 ≤ Ts → Ts ≤ Tk →
        secrecyRate (T : ℝ) (Tk : ℝ) (Rk Tk Ts) (RI Tk Ts) ≤
          secrecyRate (T : ℝ) (TkStar : ℝ) (Rk TkStar TsStar) (RI TkStar TsStar) := by
  obtain ⟨⟨TkStar, TsStar⟩, hfeas, hmax⟩ :=
    exists_optimal_Tk_Ts_on_feasible hT fun p ↦ secrecyRate (T : ℝ) (p.1 : ℝ) (Rk p.1 p.2)
      (RI p.1 p.2)
  exact ⟨TkStar, TsStar, hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2,
    fun Tk Ts h1 h2 h3 h4 ↦ hmax (Tk, Ts) ⟨h1, h2, h3, h4⟩⟩

/-- At fixed $(T, T_{\mathrm{k}}, R_{\mathrm{I}})$ with $0 \le T_{\mathrm{k}} \le T$ and $0 < T$,
the secrecy rate is uniformly bounded above by $(T - T_{\mathrm{k}}) / T \cdot R_{\mathrm{I}}$
across all quantization resolutions $Q$ (and is nonnegative when component rates are `≥ 0`). -/
theorem secrecyRate_bddAbove_in_Q {T Tk RI : ℝ} (hTk0 : 0 ≤ Tk) (hTkT : Tk ≤ T) (hT : 0 < T)
    (Rk : ℕ → ℝ) :
    (∀ Q : ℕ, secrecyRate T Tk (Rk Q) RI ≤ (T - Tk) / T * RI) ∧
      (0 ≤ RI → (∀ Q : ℕ, 0 ≤ Rk Q) → ∀ Q : ℕ, 0 ≤ secrecyRate T Tk (Rk Q) RI) ∧
      BddAbove (Set.range fun Q : ℕ ↦ secrecyRate T Tk (Rk Q) RI) :=
  ⟨fun Q ↦ secrecyRate_le_info_term T Tk (Rk Q) RI,
    fun hRI hRk Q ↦ secrecyRate_nonneg hTk0 hTkT hT (hRk Q) hRI,
    ⟨(T - Tk) / T * RI, by rintro _ ⟨Q, rfl⟩; exact secrecyRate_le_info_term T Tk (Rk Q) RI⟩⟩

end FeasibleSets

/-! ### Key-Generation Time Allocation, Rate Balancing, and Missing-Half Counterexample -/

section TimeAllocation

/-- Base high-SNR downlink information-rate term (in bits per channel use)
$\tilde{R}_{\mathrm{I}} = \log_2(\rho_{\mathrm{ab}} P / \sigma^2)$. -/
noncomputable def baseInfoRate (βab βar βrb risFactor P σSq : ℝ) : ℝ :=
  Real.logb 2 (rhoAB βab βar βrb risFactor * P / σSq)

/-- Definitional unfolding of `baseInfoRate`. -/
theorem baseInfoRate_def (βab βar βrb risFactor P σSq : ℝ) :
    baseInfoRate βab βar βrb risFactor P σSq =
      Real.logb 2 (rhoAB βab βar βrb risFactor * P / σSq) := by rfl

/-- Asymptotic opportunistic downlink information-rate approximation (in bits per channel use)
$\tilde{R}_{\mathrm{I}} + \log_2(\log L)$. -/
noncomputable def asymptoticInfoRate (βab βar βrb risFactor P σSq L : ℝ) : ℝ :=
  baseInfoRate βab βar βrb risFactor P σSq + Real.logb 2 (Real.log L)

/-- Definitional unfolding of `asymptoticInfoRate`. -/
theorem asymptoticInfoRate_def (βab βar βrb risFactor P σSq L : ℝ) :
    asymptoticInfoRate βab βar βrb risFactor P σSq L =
      baseInfoRate βab βar βrb risFactor P σSq + Real.logb 2 (Real.log L) := by rfl

/-- For $1 < L$ and strictly positive effective channel power, transmit power, and noise variance,
`asymptoticInfoRate` equals $\log_2(\log(L) \rho_{\mathrm{ab}} P / \sigma^2)$. -/
theorem asymptoticInfoRate_eq_log_mul {βab βar βrb risFactor P σSq L : ℝ}
    (hL : 1 < L) (hrho : 0 < rhoAB βab βar βrb risFactor) (hP : 0 < P) (hσ : 0 < σSq) :
    asymptoticInfoRate βab βar βrb risFactor P σSq L =
      Real.logb 2 (Real.log L * rhoAB βab βar βrb risFactor * P / σSq) := by
  have hlogL : 0 < Real.log L := Real.log_pos hL
  have hsnr : 0 < rhoAB βab βar βrb risFactor * P / σSq := by positivity
  rw [asymptoticInfoRate_def, baseInfoRate_def, ← Real.logb_mul hsnr.ne' hlogL.ne']
  congr 1
  ring

/-- Bridge connecting `asymptoticInfoRate` directly to the extreme-value scaling limit of
`ergodicOpportunisticRate` as $L \to \infty$. -/
theorem tendsto_ergodicOpportunisticRate_sub_asymptoticInfoRate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {G : ℕ → Ω → ℂ} (hIndep : iIndepFun G μ)
    {βab βar βrb risFactor P σSq : ℝ}
    (hrho : 0 < rhoAB βab βar βrb risFactor) (hP : 0 < P) (hσ : 0 < σSq)
    (hG : ∀ n : ℕ, HasLaw (G n)
      (InformationTheory.complexGaussian1D 0 (rhoAB βab βar βrb risFactor)) μ) :
    Tendsto (fun L : ℕ ↦
      ergodicOpportunisticRate μ L (fun l ↦ G l) P σSq -
        asymptoticInfoRate βab βar βrb risFactor P σSq (L : ℝ)) atTop (𝓝 0) := by
  refine (theorem4_ergodicOpportunisticRate_scaling hIndep hrho hP hσ hG).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with L hL
  rw [asymptoticInfoRate_eq_log_mul (by exact_mod_cast hL) hrho hP hσ]

/-- Absolute rate-mismatch objective
$\left|\frac{T_{\mathrm{k}}}{2 T} \bar{R}_{\mathrm{k}} -
\frac{T - T_{\mathrm{k}}}{T} R_{\mathrm{I}}\right|$ between key generation and downlink data. -/
noncomputable def tkMismatchObjective (T Tk RkBar RI : ℝ) : ℝ :=
  |Tk / (2 * T) * RkBar - (T - Tk) / T * RI|

/-- Definitional unfolding of `tkMismatchObjective`. -/
theorem tkMismatchObjective_def (T Tk RkBar RI : ℝ) :
    tkMismatchObjective T Tk RkBar RI =
      |Tk / (2 * T) * RkBar - (T - Tk) / T * RI| := by rfl

/-- Nonnegativity of `tkMismatchObjective`. -/
theorem tkMismatchObjective_nonneg (T Tk RkBar RI : ℝ) :
    0 ≤ tkMismatchObjective T Tk RkBar RI :=
  abs_nonneg _

/-- `tkMismatchObjective` vanishes if and only if the time-shared key and information rates match
identically. -/
@[simp, grind =]
theorem tkMismatchObjective_eq_zero_iff {T Tk RkBar RI : ℝ} :
    tkMismatchObjective T Tk RkBar RI = 0 ↔
      Tk / (2 * T) * RkBar = (T - Tk) / T * RI := by
  rw [tkMismatchObjective_def, abs_eq_zero, sub_eq_zero]

/-- General min-max rate-balancing principle: if `a` is continuous and strictly increasing on
`[t₀, t₁]` (`t₀ ≤ t₁`), `b` is continuous and strictly decreasing on `[t₀, t₁]`, `a t₀ ≤ b t₀`,
and `b t₁ ≤ a t₁`, then there exists a unique balance point `tStar ∈ [t₀, t₁]` where
`a tStar = b tStar` (`|a tStar - b tStar| = 0`), and `tStar` is the unique maximizer of
`fun t ↦ min (a t) (b t)` on `[t₀, t₁]`. -/
theorem existsUnique_balance_and_max_min {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {a b : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Icc t₀ t₁)) (hb_cont : ContinuousOn b (Set.Icc t₀ t₁))
    (ha_mono : StrictMonoOn a (Set.Icc t₀ t₁)) (hb_anti : StrictAntiOn b (Set.Icc t₀ t₁))
    (h₀ : a t₀ ≤ b t₀) (h₁ : b t₁ ≤ a t₁) :
    ∃ tStar ∈ Set.Icc t₀ t₁,
      a tStar = b tStar ∧
      |a tStar - b tStar| = 0 ∧
      (∀ t ∈ Set.Icc t₀ t₁, a t = b t → t = tStar) ∧
      (∀ t ∈ Set.Icc t₀ t₁, min (a t) (b t) ≤ min (a tStar) (b tStar)) ∧
      (∀ t ∈ Set.Icc t₀ t₁, t ≠ tStar → min (a t) (b t) < min (a tStar) (b tStar)) := by
  let f : ℝ → ℝ := fun t ↦ a t - b t
  have hf_cont : ContinuousOn f (Set.Icc t₀ t₁) := ha_cont.sub hb_cont
  have hf_mono : StrictMonoOn f (Set.Icc t₀ t₁) := fun x hx y hy hxy ↦
    sub_lt_sub (ha_mono hx hy hxy) (hb_anti hx hy hxy)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f t₀) (f t₁) := ⟨sub_nonpos.mpr h₀, sub_nonneg.mpr h₁⟩
  obtain ⟨tStar, htStar_mem, htStar_eq⟩ := intermediate_value_Icc ht hf_cont h0_mem
  have hab : a tStar = b tStar := sub_eq_zero.mp htStar_eq
  have hstrict : ∀ t ∈ Set.Icc t₀ t₁, t ≠ tStar →
      min (a t) (b t) < min (a tStar) (b tStar) := fun t ht_mem hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · calc min (a t) (b t) ≤ a t := min_le_left _ _
        _ < a tStar := ha_mono ht_mem htStar_mem hlt
        _ = min (a tStar) (b tStar) := by rw [hab, min_self]
    · calc min (a t) (b t) ≤ b t := min_le_right _ _
        _ < b tStar := hb_anti htStar_mem ht_mem hgt
        _ = min (a tStar) (b tStar) := by rw [hab, min_self]
  refine ⟨tStar, htStar_mem, hab, by rw [hab, sub_self, abs_zero],
    fun t ht_mem h_eq ↦ hf_mono.injOn ht_mem htStar_mem (by dsimp [f]; linarith),
    fun t ht_mem ↦ ?_, hstrict⟩
  by_cases hne : t = tStar
  · rw [hne]
  · exact (hstrict t ht_mem hne).le

/-- Repaired algebraic characterization of the nonlinear key-generation balance equation: for
$T \ne 0$, equating $\frac{T_{\mathrm{k}}}{2 T} \bar{R}_{\mathrm{k}}$ and
$\frac{T - T_{\mathrm{k}}}{T} (\tilde{R}_{\mathrm{I}} +
\log_2\log(T_{\mathrm{k}} / T_{\mathrm{s}}))$ is equivalent to
$(\bar{R}_{\mathrm{k}} / 2 + \tilde{R}_{\mathrm{I}}) T_{\mathrm{k}} +
\log_2\log(T_{\mathrm{k}} / T_{\mathrm{s}})(T_{\mathrm{k}} - T) = T \tilde{R}_{\mathrm{I}}$. -/
theorem repaired_numTk_iff {T Tk Ts RkBar RI_tilde : ℝ} (hT : T ≠ 0) :
    Tk / (2 * T) * RkBar =
        (T - Tk) / T * (RI_tilde + Real.logb 2 (Real.log (Tk / Ts))) ↔
      (RkBar / 2 + RI_tilde) * Tk +
        Real.logb 2 (Real.log (Tk / Ts)) * (Tk - T) = T * RI_tilde := by
  constructor <;> intro h
  · have hmul := congr_arg (· * T) h
    have h1 : Tk / (2 * T) * RkBar * T = RkBar / 2 * Tk := by field_simp [hT]
    have h2 : (T - Tk) / T * (RI_tilde + Real.logb 2 (Real.log (Tk / Ts))) * T =
        (T - Tk) * (RI_tilde + Real.logb 2 (Real.log (Tk / Ts))) := by field_simp [hT]
    rw [h1, h2] at hmul
    linarith
  · have h1 : Tk / (2 * T) * RkBar = (RkBar / 2 * Tk) / T := by field_simp [hT]
    have h2 : (T - Tk) / T * (RI_tilde + Real.logb 2 (Real.log (Tk / Ts))) =
        ((T - Tk) * (RI_tilde + Real.logb 2 (Real.log (Tk / Ts)))) / T := by ring
    rw [h1, h2]
    congr 1
    linarith

/-- Repaired closed-form linear-approximation time allocation
$\tilde{T}_{\mathrm{k}}^* = \frac{T \tilde{R}_{\mathrm{I}}}{\bar{R}_{\mathrm{k}} / 2 +
\tilde{R}_{\mathrm{I}}}$. -/
noncomputable def optimalTkLinear (T RkBar RI_tilde : ℝ) : ℝ :=
  T * RI_tilde / (RkBar / 2 + RI_tilde)

/-- Definitional unfolding of `optimalTkLinear`. -/
theorem optimalTkLinear_def (T RkBar RI_tilde : ℝ) :
    optimalTkLinear T RkBar RI_tilde = T * RI_tilde / (RkBar / 2 + RI_tilde) := by rfl

/-- Equivalent doubled-numerator form
$\tilde{T}_{\mathrm{k}}^* = \frac{2 T \tilde{R}_{\mathrm{I}}}{\bar{R}_{\mathrm{k}} +
2 \tilde{R}_{\mathrm{I}}}$. -/
theorem optimalTkLinear_eq_two_mul (T RkBar RI_tilde : ℝ) :
    optimalTkLinear T RkBar RI_tilde = 2 * T * RI_tilde / (RkBar + 2 * RI_tilde) := by
  rw [optimalTkLinear_def]
  have hden : RkBar + 2 * RI_tilde = 2 * (RkBar / 2 + RI_tilde) := by ring
  rw [hden, show 2 * T * RI_tilde = 2 * (T * RI_tilde) by ring,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Unhalved formula $T \tilde{R}_{\mathrm{I}} / (\bar{R}_{\mathrm{k}} + \tilde{R}_{\mathrm{I}})$
obtained when the factor $1 / 2$ on $\bar{R}_{\mathrm{k}}$ is omitted. -/
noncomputable def paperRawOptimalTk (T RkBar RI_tilde : ℝ) : ℝ :=
  T * RI_tilde / (RkBar + RI_tilde)

/-- Definitional unfolding of `paperRawOptimalTk`. -/
theorem paperRawOptimalTk_def (T RkBar RI_tilde : ℝ) :
    paperRawOptimalTk T RkBar RI_tilde = T * RI_tilde / (RkBar + RI_tilde) := by rfl

/-- Exact rate-balancing and unique secrecy-rate maximization properties of `optimalTkLinear` for
all positive $T$, $\bar{R}_{\mathrm{k}}$, and $\tilde{R}_{\mathrm{I}}$. -/
theorem optimalTkLinear_balances_rates {T RkBar RI_tilde : ℝ}
    (hT : 0 < T) (hRk : 0 < RkBar) (hRI : 0 < RI_tilde) :
    optimalTkLinear T RkBar RI_tilde ∈ Set.Ioo 0 T ∧
      optimalTkLinear T RkBar RI_tilde / (2 * T) * RkBar =
        (T - optimalTkLinear T RkBar RI_tilde) / T * RI_tilde ∧
      (∀ Tk : ℝ,
        Tk / (2 * T) * RkBar = (T - Tk) / T * RI_tilde ↔
          Tk = optimalTkLinear T RkBar RI_tilde) ∧
      secrecyRate T (optimalTkLinear T RkBar RI_tilde) RkBar RI_tilde =
        RkBar * RI_tilde / (RkBar + 2 * RI_tilde) ∧
      (∀ Tk : ℝ,
        secrecyRate T Tk RkBar RI_tilde ≤
          secrecyRate T (optimalTkLinear T RkBar RI_tilde) RkBar RI_tilde) ∧
      (∀ Tk : ℝ, Tk ≠ optimalTkLinear T RkBar RI_tilde →
        secrecyRate T Tk RkBar RI_tilde <
          secrecyRate T (optimalTkLinear T RkBar RI_tilde) RkBar RI_tilde) := by
  set tStar := optimalTkLinear T RkBar RI_tilde
  have hden : 0 < RkBar + 2 * RI_tilde := by positivity
  have htStar_eq : tStar = 2 * T * RI_tilde / (RkBar + 2 * RI_tilde) :=
    optimalTkLinear_eq_two_mul T RkBar RI_tilde
  have ht0 : 0 < tStar := by rw [htStar_eq]; positivity
  have htT : tStar < T := by
    rw [htStar_eq, div_lt_iff₀ hden]
    nlinarith
  have hkey : tStar / (2 * T) * RkBar = RkBar * RI_tilde / (RkBar + 2 * RI_tilde) := by
    rw [htStar_eq]; field_simp [hT.ne', hden.ne']
  have hinfo : (T - tStar) / T * RI_tilde = RkBar * RI_tilde / (RkBar + 2 * RI_tilde) := by
    rw [htStar_eq]; field_simp [hT.ne', hden.ne']; ring
  have hbal : tStar / (2 * T) * RkBar = (T - tStar) / T * RI_tilde := hkey.trans hinfo.symm
  have hsec : secrecyRate T tStar RkBar RI_tilde = RkBar * RI_tilde / (RkBar + 2 * RI_tilde) := by
    rw [secrecyRate_def, hkey, hinfo, min_self]
  have hiff : ∀ Tk : ℝ, Tk / (2 * T) * RkBar = (T - Tk) / T * RI_tilde ↔ Tk = tStar := fun Tk ↦ by
    rw [htStar_eq]
    constructor <;> intro h
    · rw [eq_div_iff hden.ne']
      have hmul := congr_arg (· * (2 * T)) h
      have h1 : Tk / (2 * T) * RkBar * (2 * T) = Tk * RkBar := by field_simp [hT.ne']
      have h2 : (T - Tk) / T * RI_tilde * (2 * T) = 2 * (T - Tk) * RI_tilde := by
        field_simp [hT.ne']
      linarith
    · rw [h, ← htStar_eq]; exact hbal
  have hstrict : ∀ Tk : ℝ, Tk ≠ tStar →
      secrecyRate T Tk RkBar RI_tilde < secrecyRate T tStar RkBar RI_tilde := fun Tk hne ↦ by
    rw [secrecyRate_def, hsec]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · calc min (Tk / (2 * T) * RkBar) ((T - Tk) / T * RI_tilde)
          ≤ Tk / (2 * T) * RkBar := min_le_left _ _
        _ < tStar / (2 * T) * RkBar :=
            mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hlt (by positivity)) hRk
        _ = RkBar * RI_tilde / (RkBar + 2 * RI_tilde) := hkey
    · calc min (Tk / (2 * T) * RkBar) ((T - Tk) / T * RI_tilde)
          ≤ (T - Tk) / T * RI_tilde := min_le_right _ _
        _ < (T - tStar) / T * RI_tilde :=
            mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) hT) hRI
        _ = RkBar * RI_tilde / (RkBar + 2 * RI_tilde) := hinfo
  refine ⟨⟨ht0, htT⟩, hbal, hiff, hsec, fun Tk ↦ ?_, hstrict⟩
  by_cases hne : Tk = tStar
  · rw [hne]
  · exact (hstrict Tk hne).le

/-- Existence of an interior root $T_{\mathrm{k}}^* \in (e T_{\mathrm{s}}, T)$ (in fact strictly
above `optimalTkLinear`) solving the exact nonlinear balance equation whenever
$e T_{\mathrm{s}} < \tilde{T}_{\mathrm{k}}^*$. -/
theorem exists_nonlinearTk_balance_root {T Ts RkBar RI_tilde : ℝ}
    (hTs : 0 < Ts) (hRk : 0 < RkBar) (hRI : 0 < RI_tilde)
    (he : Real.exp 1 * Ts < optimalTkLinear T RkBar RI_tilde) :
    ∃ TkStar ∈ Set.Ioo (Real.exp 1 * Ts) T,
      optimalTkLinear T RkBar RI_tilde < TkStar ∧
      TkStar / (2 * T) * RkBar =
        (T - TkStar) / T * (RI_tilde + Real.logb 2 (Real.log (TkStar / Ts))) ∧
      (RkBar / 2 + RI_tilde) * TkStar +
        Real.logb 2 (Real.log (TkStar / Ts)) * (TkStar - T) = T * RI_tilde := by
  have hT : 0 < T := by
    have hden : 0 < RkBar / 2 + RI_tilde := by positivity
    have hpos : 0 < T * RI_tilde / (RkBar / 2 + RI_tilde) :=
      lt_trans (by positivity) he
    have hTRI : 0 < T * RI_tilde := (div_pos_iff_of_pos_right hden).mp hpos
    nlinarith
  obtain ⟨⟨_, htLin_lt_T⟩, hbal_lin, _, _, _, _⟩ := optimalTkLinear_balances_rates hT hRk hRI
  set t₀ := optimalTkLinear T RkBar RI_tilde
  let f : ℝ → ℝ := fun Tk ↦
    Tk / (2 * T) * RkBar - (T - Tk) / T * (RI_tilde + Real.logb 2 (Real.log (Tk / Ts)))
  have hf_cont : ContinuousOn f (Set.Icc t₀ T) := by
    have hdiv_cont : ContinuousOn (fun Tk : ℝ ↦ Tk / Ts) (Set.Icc t₀ T) :=
      continuousOn_id.div_const Ts
    have hlog1_cont : ContinuousOn (fun Tk : ℝ ↦ Real.log (Tk / Ts)) (Set.Icc t₀ T) :=
      hdiv_cont.log fun Tk hTk ↦ ne_of_gt (div_pos (lt_of_lt_of_le (by positivity)
        (le_trans he.le hTk.1)) hTs)
    have hlog2_cont :
        ContinuousOn (fun Tk : ℝ ↦ Real.logb 2 (Real.log (Tk / Ts))) (Set.Icc t₀ T) :=
      hlog1_cont.logb fun Tk hTk ↦ by
        have hgt_e : Real.exp 1 < Tk / Ts := (lt_div_iff₀ hTs).mpr (lt_of_lt_of_le he hTk.1)
        exact ne_of_gt (lt_trans zero_lt_one
          (by simpa using Real.log_lt_log (Real.exp_pos 1) hgt_e))
    exact ((continuousOn_id.div_const (2 * T)).mul continuousOn_const).sub
      (((continuousOn_const.sub continuousOn_id).div_const T).mul
        (continuousOn_const.add hlog2_cont))
  have hf_t₀ : f t₀ < 0 := by
    dsimp only [f]
    have hgt_e : Real.exp 1 < t₀ / Ts := (lt_div_iff₀ hTs).mpr he
    have hlog1 : 1 < Real.log (t₀ / Ts) := by simpa using Real.log_lt_log (Real.exp_pos 1) hgt_e
    have hlog2 : 0 < Real.logb 2 (Real.log (t₀ / Ts)) := Real.logb_pos (by norm_num) hlog1
    have hfac : 0 < (T - t₀) / T := div_pos (sub_pos.mpr htLin_lt_T) hT
    have hlin : t₀ / (2 * T) * RkBar = (T - t₀) / T * RI_tilde := hbal_lin
    nlinarith
  have hf_T : 0 < f T := by
    dsimp only [f]
    rw [sub_self, zero_div, zero_mul, sub_zero,
      show T / (2 * T) * RkBar = RkBar / 2 by field_simp [hT.ne']]
    positivity
  obtain ⟨TkStar, hmem, hroot⟩ :=
    intermediate_value_Ioo htLin_lt_T.le hf_cont ⟨hf_t₀, hf_T⟩
  have heq : TkStar / (2 * T) * RkBar =
      (T - TkStar) / T * (RI_tilde + Real.logb 2 (Real.log (TkStar / Ts))) :=
    sub_eq_zero.mp hroot
  exact ⟨TkStar, ⟨lt_trans he hmem.1, hmem.2⟩, hmem.1, heq,
    (repaired_numTk_iff hT.ne').mp heq⟩

/-- Strict antitonicity of the nonlinear opportunistic downlink term
$T_{\mathrm{k}} \mapsto \frac{T - T_{\mathrm{k}}}{T} (\tilde{R}_{\mathrm{I}} +
\log_2\log(T_{\mathrm{k}} / T_{\mathrm{s}}))$ on $[e T_{\mathrm{s}}, T]$ whenever
$(T / (e T_{\mathrm{s}}) - 1) / \log 2 \le \tilde{R}_{\mathrm{I}}$. -/
theorem strictAntiOn_nonlinearInfoTerm {T Ts RI_tilde : ℝ}
    (hTs : 0 < Ts) (heT : Real.exp 1 * Ts ≤ T)
    (hSNR : (T / (Real.exp 1 * Ts) - 1) / Real.log 2 ≤ RI_tilde) :
    StrictAntiOn
      (fun Tk : ℝ ↦ (T - Tk) / T * (RI_tilde + Real.logb 2 (Real.log (Tk / Ts))))
      (Set.Icc (Real.exp 1 * Ts) T) := by
  let t₀ := Real.exp 1 * Ts
  have ht₀_pos : 0 < t₀ := by positivity
  have hT_pos : 0 < T := lt_of_lt_of_le ht₀_pos heT
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let b : ℝ → ℝ := fun Tk ↦ (T - Tk) / T * (RI_tilde + Real.logb 2 (Real.log (Tk / Ts)))
  have hb_cont : ContinuousOn b (Set.Icc t₀ T) := by
    have hlog1_cont : ContinuousOn (fun Tk : ℝ ↦ Real.log (Tk / Ts)) (Set.Icc t₀ T) :=
      (continuousOn_id.div_const Ts).log fun Tk hTk ↦
        ne_of_gt (div_pos (lt_of_lt_of_le ht₀_pos hTk.1) hTs)
    have hlog2_cont :
        ContinuousOn (fun Tk : ℝ ↦ Real.logb 2 (Real.log (Tk / Ts))) (Set.Icc t₀ T) :=
      hlog1_cont.logb fun Tk hTk ↦ by
        have hge_e : Real.exp 1 ≤ Tk / Ts := (le_div_iff₀ hTs).mpr hTk.1
        have hge1 : 1 ≤ Real.log (Tk / Ts) := by
          simpa using Real.log_le_log (Real.exp_pos 1) hge_e
        exact ne_of_gt (lt_of_lt_of_le zero_lt_one hge1)
    exact ((continuousOn_const.sub continuousOn_id).div_const T).mul
      (continuousOn_const.add hlog2_cont)
  refine strictAntiOn_of_deriv_neg (convex_Icc t₀ T) hb_cont fun Tk hTk ↦ ?_
  rw [interior_Icc] at hTk
  have hTk_pos : 0 < Tk := lt_trans ht₀_pos hTk.1
  have hu_gt : Real.exp 1 < Tk / Ts := (lt_div_iff₀ hTs).mpr hTk.1
  have hu_pos : 0 < Tk / Ts := lt_trans (Real.exp_pos 1) hu_gt
  have hlog_gt1 : 1 < Real.log (Tk / Ts) := by simpa using Real.log_lt_log (Real.exp_pos 1) hu_gt
  have hlog_pos : 0 < Real.log (Tk / Ts) := lt_trans zero_lt_one hlog_gt1
  have hloglog_pos : 0 < Real.logb 2 (Real.log (Tk / Ts)) := Real.logb_pos (by norm_num) hlog_gt1
  have hd1 : HasDerivAt (fun x : ℝ ↦ (T - x) / T) (-1 / T) Tk := by
    simpa [neg_div] using ((hasDerivAt_const Tk T).sub (hasDerivAt_id Tk)).div_const T
  have hd_u : HasDerivAt (fun x : ℝ ↦ x / Ts) (1 / Ts) Tk := by
    simpa [one_div] using (hasDerivAt_id Tk).div_const Ts
  have hd_log1 : HasDerivAt (fun x : ℝ ↦ Real.log (x / Ts)) (1 / Tk) Tk := by
    convert hd_u.log hu_pos.ne' using 1
    field_simp [hTs.ne', hTk_pos.ne']
  have hd_log2 : HasDerivAt (fun x : ℝ ↦ Real.logb 2 (Real.log (x / Ts)))
      (1 / (Tk * Real.log (Tk / Ts) * Real.log 2)) Tk := by
    have hd_nat : HasDerivAt (fun x : ℝ ↦ Real.log (Real.log (x / Ts)))
        (1 / (Tk * Real.log (Tk / Ts))) Tk := by
      convert hd_log1.log hlog_pos.ne' using 1; ring
    simpa only [Real.logb, div_div] using hd_nat.div_const (Real.log 2)
  have hd_b : HasDerivAt b
      ((-1 / T) * (RI_tilde + Real.logb 2 (Real.log (Tk / Ts))) +
        (T - Tk) / T * (1 / (Tk * Real.log (Tk / Ts) * Real.log 2))) Tk :=
    hd1.mul (hd_log2.const_add RI_tilde)
  rw [hd_b.deriv]
  have hfrac_lt : (T - Tk) / (Tk * Real.log (Tk / Ts) * Real.log 2) < RI_tilde := by
    have hsub_pos : 0 < T - Tk := sub_pos.mpr hTk.2
    have h1 : (T - Tk) / (Tk * Real.log (Tk / Ts) * Real.log 2) < (T - Tk) / (Tk * Real.log 2) :=
      div_lt_div_of_pos_left hsub_pos (mul_pos hTk_pos hlog2_pos)
        (mul_lt_mul_of_pos_right (lt_mul_of_one_lt_right hTk_pos hlog_gt1) hlog2_pos)
    have h2 : (T - Tk) / (Tk * Real.log 2) = (T / Tk - 1) / Real.log 2 := by
      rw [← div_div]; congr 1; field_simp [hTk_pos.ne']
    have h3 : (T / Tk - 1) / Real.log 2 < (T / t₀ - 1) / Real.log 2 :=
      div_lt_div_of_pos_right (sub_lt_sub_right (div_lt_div_of_pos_left hT_pos ht₀_pos hTk.1) 1)
        hlog2_pos
    linarith
  have hT_mul : T * ((-1 / T) * (RI_tilde + Real.logb 2 (Real.log (Tk / Ts))) +
      (T - Tk) / T * (1 / (Tk * Real.log (Tk / Ts) * Real.log 2))) =
      -(RI_tilde + Real.logb 2 (Real.log (Tk / Ts))) +
        (T - Tk) / (Tk * Real.log (Tk / Ts) * Real.log 2) := by
    field_simp [hT_pos.ne']
  exact neg_of_mul_neg_right (by linarith) hT_pos.le

/-- Existence and uniqueness of the exact nonlinear key-generation time $T_{\mathrm{k}}^* \in
(e T_{\mathrm{s}}, T)$, together with unique maximization of `secrecyRate` on
$[e T_{\mathrm{s}}, T]$, in the monotonicity regime
$(T / (e T_{\mathrm{s}}) - 1) / \log 2 \le \tilde{R}_{\mathrm{I}}$. -/
theorem existsUnique_nonlinearTk_balance_and_max {T Ts RkBar RI_tilde : ℝ}
    (hTs : 0 < Ts) (hRk : 0 < RkBar) (hRI : 0 < RI_tilde)
    (he : Real.exp 1 * Ts < optimalTkLinear T RkBar RI_tilde)
    (hSNR : (T / (Real.exp 1 * Ts) - 1) / Real.log 2 ≤ RI_tilde) :
    ∃ TkStar ∈ Set.Ioo (Real.exp 1 * Ts) T,
      TkStar / (2 * T) * RkBar =
        (T - TkStar) / T * (RI_tilde + Real.logb 2 (Real.log (TkStar / Ts))) ∧
      (∀ Tk ∈ Set.Icc (Real.exp 1 * Ts) T,
        Tk / (2 * T) * RkBar =
          (T - Tk) / T * (RI_tilde + Real.logb 2 (Real.log (Tk / Ts))) → Tk = TkStar) ∧
      (∀ Tk ∈ Set.Icc (Real.exp 1 * Ts) T, Tk ≠ TkStar →
        secrecyRate T Tk RkBar (RI_tilde + Real.logb 2 (Real.log (Tk / Ts))) <
          secrecyRate T TkStar RkBar (RI_tilde + Real.logb 2 (Real.log (TkStar / Ts)))) := by
  let t₀ := Real.exp 1 * Ts
  have hT : 0 < T := by
    have hden : 0 < RkBar / 2 + RI_tilde := by positivity
    have hpos : 0 < T * RI_tilde / (RkBar / 2 + RI_tilde) := lt_trans (by positivity) he
    have hTRI : 0 < T * RI_tilde := (div_pos_iff_of_pos_right hden).mp hpos
    nlinarith
  obtain ⟨⟨_, htLin_lt_T⟩, hbal_lin, _, _, _, _⟩ := optimalTkLinear_balances_rates hT hRk hRI
  have heT : t₀ < T := lt_trans he htLin_lt_T
  let a : ℝ → ℝ := fun Tk ↦ Tk / (2 * T) * RkBar
  let b : ℝ → ℝ := fun Tk ↦ (T - Tk) / T * (RI_tilde + Real.logb 2 (Real.log (Tk / Ts)))
  have ha_cont : ContinuousOn a (Set.Icc t₀ T) :=
    (continuousOn_id.div_const (2 * T)).mul continuousOn_const
  have hb_anti : StrictAntiOn b (Set.Icc t₀ T) :=
    strictAntiOn_nonlinearInfoTerm hTs heT.le hSNR
  have hb_cont : ContinuousOn b (Set.Icc t₀ T) := by
    have hlog1 : ContinuousOn (fun Tk : ℝ ↦ Real.log (Tk / Ts)) (Set.Icc t₀ T) :=
      (continuousOn_id.div_const Ts).log fun Tk hTk ↦
        ne_of_gt (div_pos (lt_of_lt_of_le (by positivity) hTk.1) hTs)
    refine ((continuousOn_const.sub continuousOn_id).div_const T).mul
      (continuousOn_const.add (hlog1.logb fun Tk hTk ↦ ?_))
    have hge_e : Real.exp 1 ≤ Tk / Ts := (le_div_iff₀ hTs).mpr hTk.1
    exact ne_of_gt
      (lt_of_lt_of_le zero_lt_one (by simpa using Real.log_le_log (Real.exp_pos 1) hge_e))
  have ha_mono : StrictMonoOn a (Set.Icc t₀ T) := fun x _ y _ hxy ↦
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hxy (by positivity)) hRk
  have hlog_t₀ : Real.logb 2 (Real.log (t₀ / Ts)) = 0 := by
    dsimp only [t₀]
    rw [mul_div_cancel_right₀ (Real.exp 1) hTs.ne', Real.log_exp, Real.logb_one]
  have h₀_lt : a t₀ < b t₀ := by
    dsimp only [a, b]
    rw [hlog_t₀, add_zero]
    have h1 : t₀ / (2 * T) * RkBar < optimalTkLinear T RkBar RI_tilde / (2 * T) * RkBar :=
      mul_lt_mul_of_pos_right (div_lt_div_of_pos_right he (by positivity)) hRk
    have h2 : (T - optimalTkLinear T RkBar RI_tilde) / T * RI_tilde < (T - t₀) / T * RI_tilde :=
      mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) hT) hRI
    linarith [hbal_lin]
  have h₁_lt : b T < a T := by
    dsimp only [a, b]
    rw [sub_self, zero_div, zero_mul, show T / (2 * T) * RkBar = RkBar / 2 by field_simp [hT.ne']]
    positivity
  obtain ⟨TkStar, hmem, hbal, _, huniq, _, hstrict⟩ :=
    existsUnique_balance_and_max_min heT.le ha_cont hb_cont ha_mono hb_anti h₀_lt.le h₁_lt.le
  have hne_t₀ : TkStar ≠ t₀ := fun h ↦ by rw [h] at hbal; exact h₀_lt.ne hbal
  have hne_T : TkStar ≠ T := fun h ↦ by rw [h] at hbal; exact h₁_lt.ne hbal.symm
  refine ⟨TkStar, ⟨lt_of_le_of_ne hmem.1 hne_t₀.symm, lt_of_le_of_ne hmem.2 hne_T⟩,
    hbal, huniq, fun Tk hTk hne ↦ ?_⟩
  rw [secrecyRate_def, secrecyRate_def]
  exact hstrict Tk hTk hne

/-- Counterexample demonstrating that omitting the factor of $1 / 2$ on $\bar{R}_{\mathrm{k}}$ in
`paperRawOptimalTk` and the unhalved nonlinear equation fails for *every* positive triple
$(T, \bar{R}_{\mathrm{k}}, \tilde{R}_{\mathrm{I}})$: `paperRawOptimalTk` is strictly smaller than
`optimalTkLinear`, fails to equate the component rates (leaving a positive rate mismatch),
violates the unhalved nonlinear equation at balance, and achieves a strictly smaller `secrecyRate`
than `optimalTkLinear`. -/
theorem erratum4_optimalTk_missing_half_counterexample {T RkBar RI_tilde : ℝ}
    (hT : 0 < T) (hRk : 0 < RkBar) (hRI : 0 < RI_tilde) :
    paperRawOptimalTk T RkBar RI_tilde < optimalTkLinear T RkBar RI_tilde ∧
      paperRawOptimalTk T RkBar RI_tilde / (2 * T) * RkBar ≠
        (T - paperRawOptimalTk T RkBar RI_tilde) / T * RI_tilde ∧
      0 < tkMismatchObjective T (paperRawOptimalTk T RkBar RI_tilde) RkBar RI_tilde ∧
      (let Tk := optimalTkLinear T RkBar RI_tilde
       let Ts := Tk / Real.exp 1
       Tk / (2 * T) * RkBar =
         (T - Tk) / T * (RI_tilde + Real.logb 2 (Real.log (Tk / Ts))) ∧
       (RkBar + RI_tilde) * Tk + Real.logb 2 (Real.log (Tk / Ts)) * (Tk - T) ≠ T * RI_tilde) ∧
      secrecyRate T (paperRawOptimalTk T RkBar RI_tilde) RkBar RI_tilde <
        secrecyRate T (optimalTkLinear T RkBar RI_tilde) RkBar RI_tilde := by
  obtain ⟨⟨htLin_pos, _⟩, hbal_lin, hiff_lin, _, _, hstrict⟩ :=
    optimalTkLinear_balances_rates hT hRk hRI
  have hlt : paperRawOptimalTk T RkBar RI_tilde < optimalTkLinear T RkBar RI_tilde := by
    rw [paperRawOptimalTk_def, optimalTkLinear_def]
    exact div_lt_div_of_pos_left (mul_pos hT hRI) (by positivity) (by linarith)
  have hne_bal : paperRawOptimalTk T RkBar RI_tilde / (2 * T) * RkBar ≠
      (T - paperRawOptimalTk T RkBar RI_tilde) / T * RI_tilde :=
    fun h ↦ hlt.ne ((hiff_lin _).mp h)
  have hmis_pos : 0 < tkMismatchObjective T (paperRawOptimalTk T RkBar RI_tilde) RkBar RI_tilde :=
    lt_of_le_of_ne (tkMismatchObjective_nonneg _ _ _ _)
      (fun h ↦ hne_bal (tkMismatchObjective_eq_zero_iff.mp h.symm))
  refine ⟨hlt, hne_bal, hmis_pos, ?_, hstrict _ hlt.ne⟩
  dsimp only
  set Tk := optimalTkLinear T RkBar RI_tilde
  have hquot : Tk / (Tk / Real.exp 1) = Real.exp 1 := by
    field_simp [htLin_pos.ne', (Real.exp_pos 1).ne']
  rw [hquot, Real.log_exp, Real.logb_one, add_zero, zero_mul, add_zero]
  refine ⟨hbal_lin, ?_⟩
  have hrep : (RkBar / 2 + RI_tilde) * Tk = T * RI_tilde := by
    dsimp only [Tk]; rw [optimalTkLinear_def]
    exact mul_div_cancel₀ (T * RI_tilde) (by positivity)
  intro hunhalved
  have hRkTk : RkBar / 2 * Tk = 0 := by linarith
  nlinarith [mul_pos (half_pos hRk) htLin_pos]

end TimeAllocation

/-! ### RIS Switching Interval Optimization and Low-SNR Counterexamples -/

section SwitchingInterval

/-- Repaired optimality of $T_{\mathrm{s}} = 2$ on $[2, T_{\mathrm{k}}]$: whenever both the
key-rate schedule `Rk` and information-rate schedule `RI` are antitone on $[2, T_{\mathrm{k}}]$
with $0 < T$ and $2 \le T_{\mathrm{k}} \le T$, choosing $T_{\mathrm{s}} = 2$ maximizes
`secrecyRate T Tk (Rk Ts) (RI Ts)` over $T_{\mathrm{s}} \in [2, T_{\mathrm{k}}]$. -/
theorem lemma4_optimalTs_eq_two {T Tk : ℝ} (hT : 0 < T) (hTk2 : 2 ≤ Tk) (hTkT : Tk ≤ T)
    {Rk RI : ℝ → ℝ} (hRk : AntitoneOn Rk (Set.Icc 2 Tk)) (hRI : AntitoneOn RI (Set.Icc 2 Tk))
    {Ts : ℝ} (hTs : Ts ∈ Set.Icc 2 Tk) :
    secrecyRate T Tk (Rk Ts) (RI Ts) ≤ secrecyRate T Tk (Rk 2) (RI 2) := by
  have h2_mem : (2 : ℝ) ∈ Set.Icc 2 Tk := ⟨le_rfl, hTk2⟩
  have hRk_le : Rk Ts ≤ Rk 2 := hRk h2_mem hTs hTs.1
  have hRI_le : RI Ts ≤ RI 2 := hRI h2_mem hTs hTs.1
  rw [secrecyRate_def, secrecyRate_def]
  exact min_le_min
    (mul_le_mul_of_nonneg_left hRk_le (by positivity))
    (mul_le_mul_of_nonneg_left hRI_le (div_nonneg (sub_nonneg.mpr hTkT) hT.le))

/-- Strict optimality of $T_{\mathrm{s}} = 2$ when `Rk` and `RI` are strictly antitone on
$[2, T_{\mathrm{k}}]$ and $2 \le T_{\mathrm{k}} < T$. -/
theorem lemma4_optimalTs_eq_two_strict {T Tk : ℝ} (hTk2 : 2 ≤ Tk) (hTkT : Tk < T)
    {Rk RI : ℝ → ℝ} (hRk : StrictAntiOn Rk (Set.Icc 2 Tk))
    (hRI : StrictAntiOn RI (Set.Icc 2 Tk)) {Ts : ℝ} (hTs : Ts ∈ Set.Ioc 2 Tk) :
    secrecyRate T Tk (Rk Ts) (RI Ts) < secrecyRate T Tk (Rk 2) (RI 2) := by
  have hT : 0 < T := by linarith
  have h2_mem : (2 : ℝ) ∈ Set.Icc 2 Tk := ⟨le_rfl, hTk2⟩
  have hTs_mem : Ts ∈ Set.Icc 2 Tk := ⟨hTs.1.le, hTs.2⟩
  have hRk_lt : Rk Ts < Rk 2 := hRk h2_mem hTs_mem hTs.1
  have hRI_lt : RI Ts < RI 2 := hRI h2_mem hTs_mem hTs.1
  rw [secrecyRate_def, secrecyRate_def]
  exact lt_min
    ((min_le_left _ _).trans_lt (mul_lt_mul_of_pos_left hRk_lt (by positivity)))
    ((min_le_right _ _).trans_lt
      (mul_lt_mul_of_pos_left hRI_lt (div_pos (sub_pos.mpr hTkT) hT)))

/-- Discrete-parameter optimality of $T_{\mathrm{s}} = 2$ on
$\{T_{\mathrm{s}} : \mathbb{N} \mid 2 \le T_{\mathrm{s}} \le T_{\mathrm{k}}\}$ for antitone
discrete key-rate and information-rate schedules. -/
theorem lemma4_optimalTs_eq_two_nat {T Tk : ℕ} (hTk2 : 2 ≤ Tk) (hTkT : Tk ≤ T)
    {Rk RI : ℕ → ℝ}
    (hRk : AntitoneOn Rk {Ts : ℕ | 2 ≤ Ts ∧ Ts ≤ Tk})
    (hRI : AntitoneOn RI {Ts : ℕ | 2 ≤ Ts ∧ Ts ≤ Tk}) :
    2 ∈ {Ts : ℕ | 2 ≤ Ts ∧ Ts ≤ Tk} ∧
      ∀ Ts : ℕ, 2 ≤ Ts → Ts ≤ Tk →
        secrecyRate (T : ℝ) (Tk : ℝ) (Rk Ts) (RI Ts) ≤
          secrecyRate (T : ℝ) (Tk : ℝ) (Rk 2) (RI 2) := by
  have h2_mem : 2 ∈ {Ts : ℕ | 2 ≤ Ts ∧ Ts ≤ Tk} := ⟨le_rfl, hTk2⟩
  refine ⟨h2_mem, fun Ts hTs2 hTsTk ↦ ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTk_le : (Tk : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hTkT
  have hTs_mem : Ts ∈ {n : ℕ | 2 ≤ n ∧ n ≤ Tk} := ⟨hTs2, hTsTk⟩
  rw [secrecyRate_def, secrecyRate_def]
  exact min_le_min
    (mul_le_mul_of_nonneg_left (hRk h2_mem hTs_mem hTs2) (by positivity))
    (mul_le_mul_of_nonneg_left (hRI h2_mem hTs_mem hTs2)
      (div_nonneg (sub_nonneg.mpr hTk_le) hT_pos.le))

/-- As a function of the switching interval $T_{\mathrm{s}}$, the asymptotic downlink information
rate `asymptoticInfoRate ... (Tk / Ts)` is strictly antitone on $(0, T_{\mathrm{k}})$, and hence
on $(0, T_{\mathrm{k}} / e)$. -/
theorem asymptoticInfoRate_strictAntiOn_Ts (βab βar βrb risFactor P σSq Tk : ℝ) :
    StrictAntiOn (fun Ts : ℝ ↦ asymptoticInfoRate βab βar βrb risFactor P σSq (Tk / Ts))
      (Set.Ioo 0 Tk) ∧
    StrictAntiOn (fun Ts : ℝ ↦ asymptoticInfoRate βab βar βrb risFactor P σSq (Tk / Ts))
      (Set.Ioo 0 (Tk / Real.exp 1)) := by
  have hmain : StrictAntiOn
      (fun Ts : ℝ ↦ asymptoticInfoRate βab βar βrb risFactor P σSq (Tk / Ts))
      (Set.Ioo 0 Tk) := fun x hx y hy hxy ↦ by
    have hTk_pos : 0 < Tk := lt_trans hx.1 hx.2
    have h1_lt : 1 < Tk / y := (one_lt_div hy.1).mpr hy.2
    have hdiv_lt : Tk / y < Tk / x := div_lt_div_of_pos_left hTk_pos hx.1 hxy
    have hlog_pos : 0 < Real.log (Tk / y) := Real.log_pos h1_lt
    have hlog_lt : Real.log (Tk / y) < Real.log (Tk / x) :=
      Real.log_lt_log (lt_trans zero_lt_one h1_lt) hdiv_lt
    dsimp only
    rw [asymptoticInfoRate_def, asymptoticInfoRate_def]
    exact add_lt_add_right (Real.logb_lt_logb (by norm_num) hlog_pos hlog_lt) _
  refine ⟨hmain, hmain.mono fun x hx ↦ ⟨hx.1, ?_⟩⟩
  have hTk_pos : 0 < Tk := by
    have hpos : 0 < Tk / Real.exp 1 := lt_trans hx.1 hx.2
    exact (div_pos_iff_of_pos_right (Real.exp_pos 1)).mp hpos
  exact lt_trans hx.2
    (div_lt_self hTk_pos (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]))

/-- At any fixed match probability $p_0 \in [0, 1]$ and quantization resolution $Q \ge 1$,
`effectiveSKR p₀ Q` is antitone on $(0, \infty)$. -/
theorem effectiveSKR_antitoneOn_Ts {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1)
    {Q : ℕ} (hQ : 1 ≤ Q) :
    AntitoneOn (effectiveSKR p₀ Q) (Set.Ioi 0) := by
  intro x hx y _ hxy
  have hx_pos : 0 < x := hx
  have hc : 0 ≤ (1 - Real.qaryEntropyBase 2 p₀) * Real.logb 2 (Q : ℝ) :=
    mul_nonneg (sub_nonneg.mpr (Real.qaryEntropyBase_le_one (le_refl 2) hp0 hp1))
      (Real.logb_nonneg (by norm_num) (by exact_mod_cast hQ))
  rw [effectiveSKR_def, effectiveSKR_def]
  exact div_le_div_of_nonneg_left hc (half_pos hx_pos) (by linarith)

/-- At any fixed match probability $p_0 \in [0, 1]$ with $p_0 \ne 1 / 2$ and $Q \ge 2$,
`effectiveSKR p₀ Q` is strictly antitone on $(0, \infty)$. -/
theorem effectiveSKR_strictAntiOn_Ts {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) (hpne : p₀ ≠ 1 / 2)
    {Q : ℕ} (hQ : 2 ≤ Q) :
    StrictAntiOn (effectiveSKR p₀ Q) (Set.Ioi 0) := by
  intro x hx y _ hxy
  have hx_pos : 0 < x := hx
  have hc : 0 < (1 - Real.qaryEntropyBase 2 p₀) * Real.logb 2 (Q : ℝ) :=
    mul_pos
      (sub_pos.mpr (Real.qaryEntropyBase_lt_one (le_refl 2) hp0 hp1 (by norm_num; exact hpne)))
      (Real.logb_pos (by norm_num) (by exact_mod_cast (lt_of_lt_of_le (by omega) hQ)))
  rw [effectiveSKR_def, effectiveSKR_def]
  exact div_lt_div_of_pos_left hc (half_pos hx_pos) (by linarith)

/-- Low-SNR counterexample for the theoretical Gaussian secret key rate lower bound: when pilot
estimation noise variance $\bar{\sigma}^2(T_{\mathrm{s}}) = 2 \sigma^2 / (T_{\mathrm{s}} P)$
depends on $T_{\mathrm{s}}$, at $\beta_{\mathrm{ab}} = 1$, $\beta_{\mathrm{ar}} = 0$,
$\beta_{\mathrm{rb}} = 0$, $\rho = 0$, $P = 1$, and $\sigma^2 = 5$, `skrLowerBoundClosedForm` is
strictly smaller at $T_{\mathrm{s}} = 2$ ($\log_2(36 / 35)$) than at $T_{\mathrm{s}} = 4$
($\frac{1}{2} \log_2(49 / 45)$). -/
theorem erratum5a_theoreticalSKR_not_antitone_Ts {βae βre : ℝ} (hβae : 0 ≤ βae) (hβre : 0 ≤ βre) :
    skrLowerBoundClosedForm 2 0 1 βae 0 0 βre 0 (estNoiseVar 5 2 1) = Real.logb 2 (36 / 35) ∧
      skrLowerBoundClosedForm 4 0 1 βae 0 0 βre 0 (estNoiseVar 5 4 1) =
        (1 / 2) * Real.logb 2 (49 / 45) ∧
      skrLowerBoundClosedForm 2 0 1 βae 0 0 βre 0 (estNoiseVar 5 2 1) <
        skrLowerBoundClosedForm 4 0 1 βae 0 0 βre 0 (estNoiseVar 5 4 1) := by
  have hest2 : estNoiseVar 5 2 1 = 5 := by rw [estNoiseVar_def]; norm_num
  have hest4 : estNoiseVar 5 4 1 = 5 / 2 := by rw [estNoiseVar_def]; norm_num
  have hr : rhoAB 1 0 0 0 = 1 := by rw [rhoAB_def]; norm_num
  have hval2 : skrLowerBoundClosedForm 2 0 1 βae 0 0 βre 0 (estNoiseVar 5 2 1) =
      Real.logb 2 (36 / 35) := by
    rw [hest2, skrLowerBoundClosedForm_uncorrelated 2 1 βae 0 0 βre 0 5
      zero_le_one hβae le_rfl le_rfl hβre le_rfl (by norm_num), hr]
    norm_num
  have hval4 : skrLowerBoundClosedForm 4 0 1 βae 0 0 βre 0 (estNoiseVar 5 4 1) =
      (1 / 2) * Real.logb 2 (49 / 45) := by
    rw [hest4, skrLowerBoundClosedForm_uncorrelated 4 1 βae 0 0 βre 0 (5 / 2)
      zero_le_one hβae le_rfl le_rfl hβre le_rfl (by norm_num), hr]
    norm_num
  refine ⟨hval2, hval4, ?_⟩
  rw [hval2, hval4, Real.logb, Real.logb]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt_log : 2 * Real.log (36 / 35) < Real.log (49 / 45) := by
    have hpow : 2 * Real.log (36 / 35) = Real.log ((36 / 35 : ℝ) ^ 2) := by
      rw [Real.log_pow]; ring
    rw [hpow]
    exact Real.log_lt_log (by positivity) (by norm_num)
  have hdiv : Real.log (36 / 35) / Real.log 2 < (Real.log (49 / 45) / 2) / Real.log 2 :=
    div_lt_div_of_pos_right (by linarith) hlog2_pos
  have hrew : (1 / 2) * (Real.log (49 / 45) / Real.log 2) =
      (Real.log (49 / 45) / 2) / Real.log 2 := by ring
  linarith

/-- Genuine-carrier counterexample to $T_{\mathrm{s}}^* = 2$ for practical ESKR and overall
`secrecyRate` when pilot estimation noise variance $\bar{\sigma}^2(T_{\mathrm{s}}) =
2 \sigma^2 / (T_{\mathrm{s}} P)$ depends on $T_{\mathrm{s}}$: for a half-wavelength-spaced
2-element RIS `R = risCorrelationMatrix lam u` (`lam > 0`) with $Q = 4 = 2^2$,
$\beta_{\mathrm{ab}} = \beta_{\mathrm{ar}} = \beta_{\mathrm{rb}} = 1$, $P = 1$,
$T_{\mathrm{k}} = 12$, and $T = 24$, there exists a positive noise variance
$\sigma^2 \in (0, \rho_{\mathrm{ab}})$ such that at $T_{\mathrm{s}} = 2$,
$p_0(2) = 1 / 2$ so both `effectiveSKR` and `secrecyRate` vanish identically, whereas at
$T_{\mathrm{s}} = 4 \in \{2, \dots, 12\}$, $1 / 2 < p_0(4) < 1$ and `effectiveSKR`,
`asymptoticInfoRate`, `ergodicOpportunisticRate`, and `secrecyRate` are all strictly positive. -/
theorem erratum5b_lemma4_eskr_secrecyRate_counterexample {lam : ℝ} (hlam : 0 < lam) :
    let u : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![0, EuclideanSpace.single (0 : Fin 3) (lam / 2)]
    let R : Matrix (Fin 2) (Fin 2) ℝ := risCorrelationMatrix lam u
    let rho : ℝ := rhoAB 1 1 1 (frobeniusNormSq R)
    R.PosDef ∧
      isPowerOfTwoGeTwo 4 ∧
      ∃ σSq ∈ Set.Ioo 0 rho,
        let p₀ : ℝ → ℝ := fun Ts ↦ matchProbApprox 4 (estNoiseVar σSq Ts 1 / rho)
        p₀ 2 = 1 / 2 ∧
        effectiveSKR (p₀ 2) 4 2 = 0 ∧
        secrecyRate 24 12 (effectiveSKR (p₀ 2) 4 2)
          (asymptoticInfoRate 1 1 1 (frobeniusNormSq R) 1 σSq (12 / 2)) = 0 ∧
        1 / 2 < p₀ 4 ∧ p₀ 4 < 1 ∧
        0 < effectiveSKR (p₀ 4) 4 4 ∧
        0 < asymptoticInfoRate 1 1 1 (frobeniusNormSq R) 1 σSq (12 / 4) ∧
        0 < secrecyRate 24 12 (effectiveSKR (p₀ 4) 4 4)
          (asymptoticInfoRate 1 1 1 (frobeniusNormSq R) 1 σSq (12 / 4)) ∧
        (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
          (G₂ : Fin 6 → Ω → ℂ) (G₄ : Fin 3 → Ω → ℂ),
          (∀ l : Fin 3, HasLaw (G₄ l) (InformationTheory.complexGaussian1D 0 rho) μ) →
          secrecyRate 24 12 (effectiveSKR (p₀ 2) 4 2)
            (ergodicOpportunisticRate μ 6 G₂ 1 σSq) = 0 ∧
          0 < secrecyRate 24 12 (effectiveSKR (p₀ 4) 4 4)
            (ergodicOpportunisticRate μ 3 G₄ 1 σSq)) := by
  intro u R rho
  have hdist : ‖u 1 - u 0‖ = lam / 2 := by
    simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero]
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (div_pos hlam (by norm_num))]
  have h01 : R 0 1 = 0 := by
    rw [show R 0 1 = risCorrelationMatrix lam u 0 1 from rfl, risCorrelationMatrix_apply, hdist,
      show 2 * Real.pi / lam * (lam / 2) = Real.pi by field_simp [hlam.ne'],
      Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
  have h10 : R 1 0 = 0 := by
    have hsym : R 1 0 = R 0 1 := by simp [R, risCorrelationMatrix_apply, norm_sub_rev]
    rw [hsym, h01]
  have h00 : R 0 0 = 1 := risCorrelationMatrix_diag lam u 0
  have h11 : R 1 1 = 1 := risCorrelationMatrix_diag lam u 1
  have hR_eq : R = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  have hR_pd : R.PosDef := by
    rw [hR_eq]
    exact Matrix.PosDef.one
  have hrho_eq : rho = 3 := by
    dsimp only [rho]
    rw [hR_eq, frobeniusNormSq_one, rhoAB_def]
    norm_num
  have hrho_pos : 0 < rho := by linarith
  have hQ4 : isPowerOfTwoGeTwo 4 := ⟨2, by norm_num, by norm_num⟩
  -- Find `s₀ ∈ (0, 1)` where `matchProbApprox 4 s₀ = 1 / 2`
  have htend0 := tendsto_matchProbApprox_nhdsGT_zero (Q := 4) (by norm_num)
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 1 / 2 < matchProbApprox 4 s :=
    htend0.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let s₁ : ℝ := min (δ / 2) (1 / 2)
  have hs₁_pos : 0 < s₁ := lt_min (half_pos hδ_pos) (by norm_num)
  have hs₁_lt1 : s₁ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hs₁_gt_half : 1 / 2 < matchProbApprox 4 s₁ := by
    refine hδ (y := s₁) ?_ hs₁_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hs₁_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hs1_lt_half : matchProbApprox 4 1 < 1 / 2 := by
    rw [matchProbApprox_four_one]
    have : 0 < 1 / (2 * Real.pi) := by positivity
    linarith
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := intermediate_value_Ioo' hs₁_lt1.le
    ((continuousOn_matchProbApprox 4).mono fun x hx ↦ lt_of_lt_of_le hs₁_pos hx.1)
    ⟨hs1_lt_half, hs₁_gt_half⟩
  have hs₀_pos : 0 < s₀ := lt_trans hs₁_pos hs₀_mem.1
  have hs₀_lt1 : s₀ < 1 := hs₀_mem.2
  let σSq : ℝ := rho * s₀
  have hσ_pos : 0 < σSq := mul_pos hrho_pos hs₀_pos
  have hσ_lt_rho : σSq < rho := by dsimp only [σSq]; nlinarith
  refine ⟨hR_pd, hQ4, σSq, ⟨hσ_pos, hσ_lt_rho⟩, ?_⟩
  intro p₀
  have hp2_arg : estNoiseVar σSq 2 1 / rho = s₀ := by
    dsimp only [σSq]; rw [estNoiseVar_def]; field_simp [hrho_pos.ne']
  have hp4_arg : estNoiseVar σSq 4 1 / rho = s₀ / 2 := by
    dsimp only [σSq]; rw [estNoiseVar_def]; field_simp [hrho_pos.ne']; ring
  have hp2 : p₀ 2 = 1 / 2 := by dsimp only [p₀]; rw [hp2_arg, hs₀_eq]
  have heskr2 : effectiveSKR (p₀ 2) 4 2 = 0 := by rw [hp2]; exact effectiveSKR_eq_zero_of_half 4 2
  have hp4_gt : 1 / 2 < p₀ 4 := by
    dsimp only [p₀]; rw [hp4_arg, ← hs₀_eq]
    exact matchProbApprox_strictAnti_noise (by norm_num) (half_pos hs₀_pos) (half_lt_self hs₀_pos)
  have hp4_lt : p₀ 4 < 1 := by
    dsimp only [p₀]; rw [hp4_arg]
    exact matchProbApprox_lt_one (by norm_num) (half_pos hs₀_pos)
  have heskr4 : 0 < effectiveSKR (p₀ 4) 4 4 :=
    effectiveSKR_pos (by linarith) hp4_lt.le (ne_of_gt hp4_gt) (by norm_num) (by norm_num)
  have hasym4 : 0 < asymptoticInfoRate 1 1 1 (frobeniusNormSq R) 1 σSq (12 / 4) := by
    rw [show (12 / 4 : ℝ) = 3 by norm_num,
      asymptoticInfoRate_eq_log_mul (by norm_num) hrho_pos zero_lt_one hσ_pos]
    refine Real.logb_pos (by norm_num) ?_
    have hlog3_gt1 : 1 < Real.log 3 := by
      simpa using Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    have hratio : rho * 1 / σSq = 1 / s₀ := by
      dsimp only [σSq]; field_simp [hrho_pos.ne', hs₀_pos.ne']
    have hinv_gt1 : 1 < 1 / s₀ := (one_lt_div hs₀_pos).mpr hs₀_lt1
    rw [show Real.log 3 * rhoAB 1 1 1 (frobeniusNormSq R) * 1 / σSq =
      Real.log 3 * (rho * 1 / σSq) by dsimp only [rho]; ring, hratio]
    nlinarith
  have hasym2_nn : 0 ≤ asymptoticInfoRate 1 1 1 (frobeniusNormSq R) 1 σSq (12 / 2) := by
    have hanti := (asymptoticInfoRate_strictAntiOn_Ts 1 1 1 (frobeniusNormSq R) 1 σSq 12).1
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num : (2 : ℝ) < 4)
    linarith
  have hsec2_asym : secrecyRate 24 12 (effectiveSKR (p₀ 2) 4 2)
      (asymptoticInfoRate 1 1 1 (frobeniusNormSq R) 1 σSq (12 / 2)) = 0 := by
    rw [heskr2, secrecyRate_def, mul_zero]
    exact min_eq_left (by positivity)
  have hsec4_asym : 0 < secrecyRate 24 12 (effectiveSKR (p₀ 4) 4 4)
      (asymptoticInfoRate 1 1 1 (frobeniusNormSq R) 1 σSq (12 / 4)) :=
    secrecyRate_pos (by norm_num) (by norm_num) heskr4 hasym4
  refine ⟨hp2, heskr2, hsec2_asym, hp4_gt, hp4_lt, heskr4, hasym4, hsec4_asym, ?_⟩
  intro Ω _ μ G₂ G₄ hG₄
  have herg2_nn := ergodicOpportunisticRate_nonneg μ 6 G₂ zero_le_one hσ_pos.le
  have herg4_pos := ergodicOpportunisticRate_pos (by norm_num) hG₄ hrho_pos zero_lt_one hσ_pos
  refine ⟨?_, secrecyRate_pos (by norm_num) (by norm_num) heskr4 herg4_pos⟩
  rw [heskr2, secrecyRate_def, mul_zero]
  exact min_eq_left (by positivity)

end SwitchingInterval

/-! ### Quantization Resolution Optimization and Balanced Secrecy Rate -/

section QuantizationOptimization

/-- Repaired balanced secrecy rate
$\frac{\bar{R}_{\mathrm{k}} R_{\mathrm{I}}}{\bar{R}_{\mathrm{k}} + 2 R_{\mathrm{I}}}$ attained at
the rate-balancing allocation $T_{\mathrm{k}}^*$. -/
noncomputable def balancedSecrecyRate (RkBar RI : ℝ) : ℝ :=
  RkBar * RI / (RkBar + 2 * RI)

/-- Definitional unfolding of `balancedSecrecyRate`. -/
theorem balancedSecrecyRate_def (RkBar RI : ℝ) :
    balancedSecrecyRate RkBar RI = RkBar * RI / (RkBar + 2 * RI) := by rfl

/-- Unhalved balanced-rate expression
$\frac{\bar{R}_{\mathrm{k}} R_{\mathrm{I}}}{2 (\bar{R}_{\mathrm{k}} + R_{\mathrm{I}})}$ obtained
from substituting `paperRawOptimalTk` into `secrecyRate`. -/
noncomputable def paperRawBalancedObjective (RkBar RI : ℝ) : ℝ :=
  RkBar * RI / (2 * (RkBar + RI))

/-- Definitional unfolding of `paperRawBalancedObjective`. -/
theorem paperRawBalancedObjective_def (RkBar RI : ℝ) :
    paperRawBalancedObjective RkBar RI = RkBar * RI / (2 * (RkBar + RI)) := by rfl

/-- Exact evaluation of `secrecyRate` at any rate-balancing time allocation $T_{\mathrm{k}}^*$:
whenever $0 < T$, $0 < \bar{R}_{\mathrm{k}} + 2 R_{\mathrm{I}}$, and
$\frac{T_{\mathrm{k}}^*}{2 T} \bar{R}_{\mathrm{k}} =
\frac{T - T_{\mathrm{k}}^*}{T} R_{\mathrm{I}}$, we have
$T_{\mathrm{k}}^* = \frac{2 T R_{\mathrm{I}}}{\bar{R}_{\mathrm{k}} + 2 R_{\mathrm{I}}}$ and
`secrecyRate T TkStar RkBar RI = balancedSecrecyRate RkBar RI`. -/
theorem balancedSecrecyRate_eq {T TkStar RkBar RI : ℝ}
    (hT : 0 < T) (hden : 0 < RkBar + 2 * RI)
    (hbal : TkStar / (2 * T) * RkBar = (T - TkStar) / T * RI) :
    TkStar = 2 * T * RI / (RkBar + 2 * RI) ∧
      secrecyRate T TkStar RkBar RI = balancedSecrecyRate RkBar RI := by
  have hTk_eq : TkStar = 2 * T * RI / (RkBar + 2 * RI) := by
    rw [eq_div_iff hden.ne']
    have hmul := congr_arg (· * (2 * T)) hbal
    have h1 : TkStar / (2 * T) * RkBar * (2 * T) = TkStar * RkBar := by field_simp [hT.ne']
    have h2 : (T - TkStar) / T * RI * (2 * T) = 2 * (T - TkStar) * RI := by field_simp [hT.ne']
    linarith
  refine ⟨hTk_eq, ?_⟩
  rw [secrecyRate_def, ← hbal, min_self, hTk_eq, balancedSecrecyRate_def]
  field_simp [hT.ne', hden.ne']

/-- Substituting `paperRawOptimalTk` into `secrecyRate` yields `paperRawBalancedObjective` when
$0 < T$, $0 \le \bar{R}_{\mathrm{k}}$, $0 \le R_{\mathrm{I}}$, and
$0 < \bar{R}_{\mathrm{k}} + R_{\mathrm{I}}$. -/
theorem secrecyRate_paperRawOptimalTk_eq {T RkBar RI : ℝ}
    (hT : 0 < T) (hRk : 0 ≤ RkBar) (hRI : 0 ≤ RI) (hden : 0 < RkBar + RI) :
    secrecyRate T (paperRawOptimalTk T RkBar RI) RkBar RI =
      paperRawBalancedObjective RkBar RI := by
  have hkey : paperRawOptimalTk T RkBar RI / (2 * T) * RkBar =
      RkBar * RI / (2 * (RkBar + RI)) := by
    rw [paperRawOptimalTk_def]; field_simp [hT.ne', hden.ne']
  have hinfo : (T - paperRawOptimalTk T RkBar RI) / T * RI = RkBar * RI / (RkBar + RI) := by
    rw [paperRawOptimalTk_def]; field_simp [hT.ne', hden.ne']; ring
  rw [secrecyRate_def, hkey, hinfo, paperRawBalancedObjective_def]
  refine min_eq_left ?_
  have hnn : 0 ≤ RkBar * RI / (RkBar + RI) := by positivity
  rw [show RkBar * RI / (2 * (RkBar + RI)) = (RkBar * RI / (RkBar + RI)) / 2 by
    rw [div_div, mul_comm (RkBar + RI) 2]]
  linarith

/-- For all strictly positive $\bar{R}_{\mathrm{k}}$ and $R_{\mathrm{I}}$,
`paperRawBalancedObjective RkBar RI` is strictly smaller than `balancedSecrecyRate RkBar RI`. -/
theorem paperRawBalancedObjective_lt_balancedSecrecyRate {RkBar RI : ℝ}
    (hRk : 0 < RkBar) (hRI : 0 < RI) :
    paperRawBalancedObjective RkBar RI < balancedSecrecyRate RkBar RI := by
  rw [paperRawBalancedObjective_def, balancedSecrecyRate_def]
  exact div_lt_div_of_pos_left (mul_pos hRk hRI) (by positivity) (by linarith)

/-- Nonnegativity and strict upper bound `balancedSecrecyRate RkBar RI < RI` for
$0 \le \bar{R}_{\mathrm{k}}$ and $0 < R_{\mathrm{I}}$. -/
theorem balancedSecrecyRate_bounds {RkBar RI : ℝ} (hRk : 0 ≤ RkBar) (hRI : 0 < RI) :
    0 ≤ balancedSecrecyRate RkBar RI ∧ balancedSecrecyRate RkBar RI < RI := by
  rw [balancedSecrecyRate_def]
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  nlinarith

/-- For every $R_{\mathrm{I}} > 0$, `RkBar ↦ balancedSecrecyRate RkBar RI` is strictly increasing
on $[0, \infty)$. -/
theorem balancedSecrecyRate_strictMonoOn_keyRate {RI : ℝ} (hRI : 0 < RI) :
    StrictMonoOn (fun RkBar : ℝ ↦ balancedSecrecyRate RkBar RI) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have h1 : 0 ≤ r₁ := hr₁
  have h2 : 0 ≤ r₂ := hr₂
  dsimp only
  rw [balancedSecrecyRate_def, balancedSecrecyRate_def,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_pos_of_pos hRI]

/-- Exact equivalence between maximizing `balancedSecrecyRate (Rk Q) RI` and maximizing `Rk Q`
over *any* candidate set `S : Set ℕ` of quantization resolutions (including the infinite
power-of-two set $\{2^K \mid K \ge 1\}$) when $R_{\mathrm{I}} > 0$ and `Rk` is `≥ 0` on `S`. -/
theorem balancedSecrecyRate_max_iff_keyRate_max {S : Set ℕ} {Rk : ℕ → ℝ} {RI : ℝ}
    (hRI : 0 < RI) (hRk : ∀ Q ∈ S, 0 ≤ Rk Q) {QStar : ℕ} (hQStar : QStar ∈ S) :
    (∀ Q ∈ S, balancedSecrecyRate (Rk Q) RI ≤ balancedSecrecyRate (Rk QStar) RI) ↔
      (∀ Q ∈ S, Rk Q ≤ Rk QStar) := by
  have hmono := balancedSecrecyRate_strictMonoOn_keyRate hRI
  refine ⟨fun h Q hQ ↦ ?_, fun h Q hQ ↦
    hmono.monotoneOn (hRk Q hQ) (hRk QStar hQStar) (h Q hQ)⟩
  exact (hmono.le_iff_le (hRk Q hQ) (hRk QStar hQStar)).mp (h Q hQ)

/-- Attainment of an optimal power-of-two quantization resolution $Q^* \in \{2^K \mid 1 \le K \le
K_{\max}\}$ for any finite ADC bit-budget $K_{\max} \ge 1$ and any rate objective `f : ℕ → ℝ`. -/
theorem exists_optimal_Q_bdd {K_max : ℕ} (hK : 1 ≤ K_max) (f : ℕ → ℝ) :
    ∃ QStar : ℕ,
      (∃ K : ℕ, 1 ≤ K ∧ K ≤ K_max ∧ QStar = 2 ^ K) ∧
      isPowerOfTwoGeTwo QStar ∧
      ∀ Q : ℕ, (∃ K : ℕ, 1 ≤ K ∧ K ≤ K_max ∧ Q = 2 ^ K) → f Q ≤ f QStar := by
  obtain ⟨KStar, hKStar_mem, hKStar_max⟩ :=
    Finset.exists_max_image (Finset.Icc 1 K_max) (fun K ↦ f (2 ^ K))
      (Finset.nonempty_Icc.mpr hK)
  rw [Finset.mem_Icc] at hKStar_mem
  refine ⟨2 ^ KStar, ⟨KStar, hKStar_mem.1, hKStar_mem.2, rfl⟩,
    ⟨KStar, hKStar_mem.1, rfl⟩, ?_⟩
  rintro Q ⟨K, hK1, hK2, rfl⟩
  exact hKStar_max K (Finset.mem_Icc.mpr ⟨hK1, hK2⟩)

/-- Attainment of a globally optimal quantization resolution $Q^* \in \{2^K \mid K \ge 1\}$ over
the entire infinite power-of-two set for any key-rate sequence `Rk` with `0 ≤ Rk 2` and
`Rk (2 ^ K) → 0` as `K → ∞` (`0 < RI`). -/
theorem exists_optimal_Q_of_tendsto_zero {Rk : ℕ → ℝ} {RI : ℝ}
    (hRI : 0 < RI) (hRk_nn : ∀ Q : ℕ, isPowerOfTwoGeTwo Q → 0 ≤ Rk Q)
    (htend : Tendsto (fun K : ℕ ↦ Rk (2 ^ K)) atTop (𝓝 0)) :
    ∃ QStar : ℕ, isPowerOfTwoGeTwo QStar ∧
      (∀ Q : ℕ, isPowerOfTwoGeTwo Q → Rk Q ≤ Rk QStar) ∧
      (∀ Q : ℕ, isPowerOfTwoGeTwo Q →
        balancedSecrecyRate (Rk Q) RI ≤ balancedSecrecyRate (Rk QStar) RI) := by
  by_cases hall : ∀ K : ℕ, 1 ≤ K → Rk (2 ^ K) ≤ 0
  · have h2 : isPowerOfTwoGeTwo 2 := ⟨1, le_rfl, (pow_one 2).symm⟩
    have hRk2_ge : ∀ Q : ℕ, isPowerOfTwoGeTwo Q → Rk Q ≤ Rk 2 := by
      rintro Q ⟨K, hK, rfl⟩
      exact (hall K hK).trans (hRk_nn 2 h2)
    exact ⟨2, h2, hRk2_ge,
      (balancedSecrecyRate_max_iff_keyRate_max (S := {Q | isPowerOfTwoGeTwo Q})
        hRI hRk_nn h2).mpr hRk2_ge⟩
  · push Not at hall
    obtain ⟨K₀, hK₀1, hK₀_pos⟩ := hall
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hK₀_pos))
    let K_max := max K₀ N
    have hK_max1 : 1 ≤ K_max := le_trans hK₀1 (le_max_left _ _)
    obtain ⟨QStar, ⟨KStar, hKS1, hKS2, rfl⟩, hQS_pow, hQS_bdd⟩ :=
      exists_optimal_Q_bdd hK_max1 Rk
    have hK₀_le : Rk (2 ^ K₀) ≤ Rk (2 ^ KStar) :=
      hQS_bdd (2 ^ K₀) ⟨K₀, hK₀1, le_max_left _ _, rfl⟩
    have hglobal : ∀ Q : ℕ, isPowerOfTwoGeTwo Q → Rk Q ≤ Rk (2 ^ KStar) := by
      rintro Q ⟨K, hK1, rfl⟩
      by_cases hle : K ≤ K_max
      · exact hQS_bdd (2 ^ K) ⟨K, hK1, hle, rfl⟩
      · push Not at hle
        exact (hN K (le_trans (le_max_right _ _) hle.le)).le.trans hK₀_le
    exact ⟨2 ^ KStar, hQS_pow, hglobal,
      (balancedSecrecyRate_max_iff_keyRate_max (S := {Q | isPowerOfTwoGeTwo Q})
        hRI hRk_nn hQS_pow).mpr hglobal⟩

end QuantizationOptimization

/-! ### End-to-End Intended-Domain Physical RIS Non-Vacuity -/

section JointNonVacuity

private theorem besselJ_zero_bounds_of_mem_Ioc {x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 2) :
    1 - x ^ 2 / 4 ≤ Real.besselJ 0 x ∧ Real.besselJ 0 x ≤ 1 - x ^ 2 / 4 + x ^ 4 / 64 := by
  let f : ℕ → ℝ := fun j ↦ (x / 2) ^ (2 * j) / ((j.factorial : ℝ) * (j.factorial : ℝ))
  have hsum : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * f j) (Real.besselJ 0 x) := by
    have h0 := Real.hasSum_besselJ_natCast 0 x
    rw [Nat.cast_zero] at h0
    refine h0.congr_fun fun j ↦ ?_
    dsimp only [f]
    simp only [add_zero, mul_div_assoc]
  have htend := hsum.tendsto_sum_nat
  have hx_sq : (x / 2) ^ 2 ≤ 1 := by nlinarith
  have hfa : Antitone f := antitone_nat_of_succ_le fun j ↦ by
    dsimp only [f]
    have hnum : (x / 2) ^ (2 * (j + 1)) = (x / 2) ^ (2 * j) * (x / 2) ^ 2 := by
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add]
    have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    have hfac1 : (j.factorial : ℝ) ≤ ((j + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ j)
    have hden_le : (j.factorial : ℝ) * (j.factorial : ℝ) ≤
        ((j + 1).factorial : ℝ) * ((j + 1).factorial : ℝ) :=
      mul_le_mul hfac1 hfac1 hfac_pos.le (by positivity)
    calc (x / 2) ^ (2 * (j + 1)) / (((j + 1).factorial : ℝ) * ((j + 1).factorial : ℝ))
        ≤ (x / 2) ^ (2 * (j + 1)) / ((j.factorial : ℝ) * (j.factorial : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      _ = ((x / 2) ^ (2 * j) * (x / 2) ^ 2) / ((j.factorial : ℝ) * (j.factorial : ℝ)) := by
          rw [hnum]
      _ ≤ ((x / 2) ^ (2 * j) * 1) / ((j.factorial : ℝ) * (j.factorial : ℝ)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hx_sq (by positivity)) (by positivity)
      _ = (x / 2) ^ (2 * j) / ((j.factorial : ℝ) * (j.factorial : ℝ)) := by rw [mul_one]
  have hlb := hfa.alternating_series_le_tendsto htend 1
  have hub := hfa.tendsto_le_alternating_series htend 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, f, Nat.factorial] at hlb hub
  constructor <;> [linarith [hlb]; linarith [hub]]

private theorem pearsonCorr_tenth_bounds {lam : ℝ} (hlam : 0 < lam) :
    0 < pearsonCorr (lam / 10) lam ∧ pearsonCorr (lam / 10) lam < 9 / 10 := by
  rw [pearsonCorr_def]
  have harg : 2 * Real.pi * (lam / 10) / lam = Real.pi / 5 := by field_simp [hlam.ne']; ring
  rw [harg]
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hx0 : 0 < Real.pi / 5 := by positivity
  have hx2 : Real.pi / 5 ≤ 2 := by linarith
  obtain ⟨hlb, hub⟩ := besselJ_zero_bounds_of_mem_Ioc hx0 hx2
  have hb_pos : 0 < Real.besselJ 0 (Real.pi / 5) := by nlinarith
  have hb_lt : Real.besselJ 0 (Real.pi / 5) < 93 / 100 := by
    have hsq_lb : (3 / 5 : ℝ) ^ 2 < (Real.pi / 5) ^ 2 := by nlinarith
    have hsq_ub : (Real.pi / 5) ^ 2 < (4 / 5 : ℝ) ^ 2 := by nlinarith
    nlinarith
  exact ⟨sq_pos_of_pos hb_pos, by nlinarith⟩

private theorem half_lt_matchProbApprox_four_of_le_tenth {s : ℝ} (hs0 : 0 < s)
    (hs10 : s ≤ 1 / 10) :
    1 / 2 < matchProbApprox 4 s := by
  have hend : matchProbKernel s (Real.pi / (4 : ℕ)) / 2 ≥ 5 / 11 := by
    rw [matchProbKernel_def, Nat.cast_ofNat, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsq : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsq]
    have hden : 0 < (1 / 2 : ℝ) + s * (1 / 2) := by positivity
    rw [ge_iff_le, div_div, le_div_iff₀ (by positivity)]
    linarith
  have hker6 : matchProbKernel s (Real.pi / 6) ≥ 10 / 13 := by
    rw [matchProbKernel_def]
    have hsin6 : (Real.sin (Real.pi / 6)) ^ 2 = 1 / 4 := by rw [Real.sin_pi_div_six]; norm_num
    have hcos6 : (Real.cos (Real.pi / 6)) ^ 2 = 3 / 4 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi / 6), hsin6]
    rw [hsin6, hcos6, ge_iff_le, le_div_iff₀ (by positivity)]
    linarith
  have hint : Real.pi / 12 * (10 / 13) ≤
      ∫ θ in (0 : ℝ)..(Real.pi / (4 : ℕ)), matchProbKernel s θ := by
    rw [Nat.cast_ofNat]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_matchProbKernel hs0).intervalIntegrable (μ := volume) 0 (Real.pi / 6))
      ((continuous_matchProbKernel hs0).intervalIntegrable (μ := volume)
        (Real.pi / 6) (Real.pi / 4))).symm
    have h1 : 0 ≤ ∫ θ in (0 : ℝ)..(Real.pi / 6), matchProbKernel s θ :=
      intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ matchProbKernel_nonneg hs0.le θ
    have h2 : Real.pi / 12 * (10 / 13) ≤
        ∫ θ in (Real.pi / 6)..(Real.pi / 4), matchProbKernel s θ := by
      calc Real.pi / 12 * (10 / 13)
          = ∫ _θ in (Real.pi / 6)..(Real.pi / 4), (10 / 13 : ℝ) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ θ in (Real.pi / 6)..(Real.pi / 4), matchProbKernel s θ :=
              intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
                intervalIntegrable_const
                ((continuous_matchProbKernel hs0).intervalIntegrable _ _) fun θ hθ ↦
                le_trans hker6 ((matchProbKernel_strictMonoOn hs0).monotoneOn
                  ⟨by positivity, by linarith [Real.pi_pos]⟩
                  ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩ hθ.1)
    linarith
  rw [matchProbApprox_def]
  have hmul : (4 : ℕ) / (2 * Real.pi) * (Real.pi / 12 * (10 / 13)) = (5 / 39 : ℝ) := by
    rw [Nat.cast_ofNat]; field_simp [Real.pi_ne_zero]; ring
  have h2 := mul_le_mul_of_nonneg_left hint (by positivity : (0 : ℝ) ≤ (4 : ℕ) / (2 * Real.pi))
  linarith

/-- **End-to-end physical RIS system non-vacuity**: for a correlated 2-element RIS with
quarter-wavelength spacing (`R = risCorrelationMatrix lam u`, `lam > 0`) and concrete protocol
parameters $T = 100$, $T_{\mathrm{k}} = 20$, $T_{\mathrm{s}} = 2$, $L = 10$, $F = 10$, $Q = 4$,
$P = 10$, $\sigma^2 = 1 / 10$, $\beta_{\mathrm{ab}} = 1$, $\beta_{\mathrm{ae}} = 2$ (Eve's direct
channel strictly stronger than Bob's!), $\beta_{\mathrm{ar}} = \beta_{\mathrm{rb}} =
\beta_{\mathrm{re}} = 1$, and $d = \lambda / 10$, there exists a concrete canonical probability
space $(\Omega, \mu)$ carrying the direct channels, opportunistic RIS candidate channels, and
joint noisy channel estimates such that **simultaneously**:
1. `(T, Tk, Ts, Q)` satisfies `feasibleProtocolTriple 100 20 2 4`,
2. `R.PosDef`, `R.PosSemidef`, and `2 < frobeniusNormSq R`,
3. `0 < pearsonCorr (lam / 10) lam` and `pearsonCorr (lam / 10) lam < 1`,
4. `(estimateJointCov ...).PosDef`, `0 < skrLowerBoundRV ...`, `skrLowerBoundClosedForm ... > 0`,
   and Eve's mutual-information secrecy leakage (in bits) is finite and strictly positive,
5. `0 < keyLength F Q` and `0 < effectiveSKR (matchProbApprox Q ...) Q Ts`,
6. the keyless direct-channel wiretap secrecy rate vanishes identically
   (`keylessWiretapSecrecyRate μ h_ab h_ae P σSq = 0`), **whereas**
7. the RIS key-based secrecy rate `secrecyRate` is **strictly positive** under both the exact
   `ergodicOpportunisticRate` and `asymptoticInfoRate`. -/
theorem ris_system_joint_nonvacuity {lam : ℝ} (hlam : 0 < lam) :
    let u : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![0, EuclideanSpace.single (0 : Fin 3) (lam / 4)]
    let R : Matrix (Fin 2) (Fin 2) ℝ := risCorrelationMatrix lam u
    let risF : ℝ := frobeniusNormSq R
    let ρ : ℝ := pearsonCorr (lam / 10) lam
    let σBarSq : ℝ := estNoiseVar (1 / 10) 2 10
    let rAB : ℝ := rhoAB 1 1 1 risF
    let p₀ : ℝ := matchProbApprox 4 (σBarSq / rAB)
    feasibleProtocolTriple 100 20 2 4 ∧
      R.PosDef ∧ R.PosSemidef ∧ (2 : ℝ) < risF ∧
      0 < ρ ∧ ρ < 1 ∧
      (estimateJointCov ρ 1 2 1 1 1 risF σBarSq).PosDef ∧
      0 < skrLowerBoundClosedForm 2 ρ 1 2 1 1 1 risF σBarSq ∧
      0 < keyLength 10 4 ∧
      0 < effectiveSKR p₀ 4 2 ∧
      0 < asymptoticInfoRate 1 1 1 risF 10 (1 / 10) 10 ∧
      0 < secrecyRate 100 20 (effectiveSKR p₀ 4 2)
        (asymptoticInfoRate 1 1 1 risF 10 (1 / 10) 10) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (h_ab h_ae G_ab G_ba G_ae : Ω → ℂ) (G : Fin 10 → Ω → ℂ),
        HasLaw h_ab (InformationTheory.complexGaussian1D 0 1) μ ∧
        HasLaw h_ae (InformationTheory.complexGaussian1D 0 2) μ ∧
        iIndepFun G μ ∧
        (∀ l : Fin 10, HasLaw (G l) (InformationTheory.complexGaussian1D 0 rAB) μ) ∧
        HasLaw (fun ω ↦ ![G_ab ω, G_ba ω, G_ae ω])
          (properComplexGaussianMeasure 0 (estimateJointCov ρ 1 2 1 1 1 risF σBarSq)) μ ∧
        0 < skrLowerBoundRV 2 G_ab G_ba G_ae μ ∧
        0 < (mutualInfoRV G_ab G_ae μ).toReal / Real.log 2 ∧
        keylessWiretapSecrecyRate μ h_ab h_ae 10 (1 / 10) = 0 ∧
        0 < secrecyRate 100 20 (effectiveSKR p₀ 4 2)
          (ergodicOpportunisticRate μ 10 G 10 (1 / 10)) := by
  intro u R risF ρ σBarSq rAB p₀
  have hfeas : feasibleProtocolTriple 100 20 2 4 :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num, by norm_num⟩⟩
  -- 1. Correlated quarter-wavelength RIS matrix `R`
  have hdist : ‖u 1 - u 0‖ = lam / 4 := by
    simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero]
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (div_pos hlam (by norm_num))]
  have h01 : R 0 1 = 2 / Real.pi := by
    rw [show R 0 1 = risCorrelationMatrix lam u 0 1 from rfl, risCorrelationMatrix_apply, hdist,
      show 2 * Real.pi / lam * (lam / 4) = Real.pi / 2 by field_simp [hlam.ne']; ring,
      Real.sinc_of_ne_zero (by positivity), Real.sin_pi_div_two]
    field_simp [Real.pi_ne_zero]
  have h10 : R 1 0 = 2 / Real.pi := by
    have hsym : R 1 0 = R 0 1 := by simp [R, risCorrelationMatrix_apply, norm_sub_rev]
    rw [hsym, h01]
  have h00 : R 0 0 = 1 := risCorrelationMatrix_diag lam u 0
  have h11 : R 1 1 = 1 := risCorrelationMatrix_diag lam u 1
  have hR_pd : R.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply, h01, h10], fun v hv ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h00, h01, h10, h11]
    have hcoeff : 0 < 1 - 4 / Real.pi ^ 2 := by
      rw [sub_pos, div_lt_one (sq_pos_of_pos Real.pi_pos)]
      nlinarith [Real.pi_gt_three]
    rw [show v 0 * (1 * v 0 + 2 / Real.pi * v 1) + v 1 * (2 / Real.pi * v 0 + 1 * v 1) =
      (v 0 + 2 / Real.pi * v 1) ^ 2 + (1 - 4 / Real.pi ^ 2) * v 1 ^ 2 by ring]
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> [exact h0; exact hv1])
      rw [hv1, mul_zero, add_zero]; positivity
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hcoeff (sq_pos_of_ne_zero hv1))
  have hrisF_eq : risF = 2 + 8 / Real.pi ^ 2 := by
    dsimp only [risF]; simp only [frobeniusNormSq_def, Fin.sum_univ_two, h00, h01, h10, h11]; ring
  have hrisF_gt2 : (2 : ℝ) < risF := by
    rw [hrisF_eq]; linarith [show 0 < 8 / Real.pi ^ 2 by positivity]
  have hrisF_nn : 0 ≤ risF := by linarith
  -- 2. Spatial correlation bounds
  obtain ⟨hρ_pos, hρ_lt9⟩ := pearsonCorr_tenth_bounds hlam
  have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hρ_abs : |ρ| ≤ 1 := by rw [abs_of_pos hρ_pos]; exact hρ_lt1.le
  -- 3. Estimation covariance & positive theoretical SKR
  have hσBar_eq : σBarSq = 1 / 100 := by dsimp only [σBarSq]; rw [estNoiseVar_def]; norm_num
  have hσBar_pos : 0 < σBarSq := by rw [hσBar_eq]; norm_num
  have hcov_pd : (estimateJointCov ρ 1 2 1 1 1 risF σBarSq).PosDef :=
    estimateJointCov_posDef hρ_abs zero_le_one (by norm_num) zero_le_one zero_le_one
      zero_le_one hrisF_nn hσBar_pos
  have hrAB_gt3 : 3 < rAB := by dsimp only [rAB]; rw [rhoAB_def]; linarith
  have hrAE_gt4 : 4 < rhoAE 2 1 1 risF := by rw [rhoAE_def]; linarith
  have hskr_pos : 0 < skrLowerBoundClosedForm 2 ρ 1 2 1 1 1 risF σBarSq := by
    rw [skrLowerBoundClosedForm_def, show (1 : ℝ) / (2 / 2) = 1 by norm_num, one_mul]
    refine Real.logb_pos (by norm_num) ?_
    set a := rAB
    set e := rhoAE 2 1 1 risF
    have he_eq : e = a + 1 := by dsimp only [a, e, rAB]; rw [rhoAB_def, rhoAE_def]; ring
    have hcs := rhoABAE_sq_le ρ (βab := 1) (βae := 2) (βar := 1) (βrb := 1) (βre := 1)
      (risFactor := risF) zero_le_one (by norm_num) zero_le_one zero_le_one zero_le_one hrisF_nn
    have hρ2 : ρ ^ 2 < 81 / 100 := by dsimp only [ρ] at hρ_pos ⊢; nlinarith
    have hden_pos : 0 < σBarSq * (2 * a + σBarSq) * rhoAETilde 2 1 1 risF σBarSq := by
      rw [rhoAETilde_def]; change 0 < σBarSq * (2 * a + σBarSq) * (e + σBarSq); positivity
    rw [one_lt_div hden_pos, rhoABTilde_def, rhoAETilde_def]
    change σBarSq * (2 * a + σBarSq) * (e + σBarSq) <
      ((a + σBarSq) * (e + σBarSq) - (rhoABAE ρ 1 2 1 1 1 risF) ^ 2) * (a + σBarSq)
    have hcs' : (rhoABAE ρ 1 2 1 1 1 risF) ^ 2 ≤ (81 / 100) * a * e := by
      have hae_pos : 0 < a * e := by positivity
      calc (rhoABAE ρ 1 2 1 1 1 risF) ^ 2 ≤ ρ ^ 2 * a * e := hcs
        _ ≤ (81 / 100) * a * e := by nlinarith
    have halg : ((a + σBarSq) * (e + σBarSq) - (81 / 100) * a * e) * (a + σBarSq) -
        σBarSq * (2 * a + σBarSq) * (e + σBarSq) =
        a * ((19 / 100) * e * (a + σBarSq) - σBarSq * (e - a)) := by ring
    rw [he_eq] at hcs'
    rw [he_eq, hσBar_eq] at halg ⊢
    nlinarith
  -- 4. Key length, practical ESKR, and asymptotic information rate
  have hkey_pos : 0 < keyLength 10 4 := keyLength_pos (by norm_num) (by norm_num)
  have hs_pos : 0 < σBarSq / rAB := div_pos hσBar_pos (by linarith)
  have hs_le10 : σBarSq / rAB ≤ 1 / 10 := by
    rw [hσBar_eq, div_le_iff₀ (by linarith)]; linarith
  have hp0_gt : 1 / 2 < p₀ := half_lt_matchProbApprox_four_of_le_tenth hs_pos hs_le10
  have hp0_lt : p₀ < 1 := matchProbApprox_lt_one (by norm_num) hs_pos
  have heskr_pos : 0 < effectiveSKR p₀ 4 2 :=
    effectiveSKR_pos (by linarith) hp0_lt.le (ne_of_gt hp0_gt) (by norm_num) (by norm_num)
  have hasym_pos : 0 < asymptoticInfoRate 1 1 1 risF 10 (1 / 10) 10 := by
    rw [asymptoticInfoRate_eq_log_mul (by norm_num) (by linarith) (by norm_num) (by norm_num)]
    have hlog10 : 1 < Real.log 10 := by
      simpa using Real.log_lt_log (Real.exp_pos 1)
        (lt_trans Real.exp_one_lt_three (by norm_num : (3 : ℝ) < 10))
    exact Real.logb_pos (by norm_num) (by nlinarith)
  have hsec_asym : 0 < secrecyRate 100 20 (effectiveSKR p₀ 4 2)
      (asymptoticInfoRate 1 1 1 risF 10 (1 / 10) 10) :=
    secrecyRate_pos (by norm_num) (by norm_num) heskr_pos hasym_pos
  -- 5. Concrete joint probability space `(Ω, μ)`
  let ν_ab : Measure ℂ := InformationTheory.complexGaussian1D 0 1
  let ν_ae : Measure ℂ := InformationTheory.complexGaussian1D 0 2
  let ν_G : Measure (Fin 10 → ℂ) :=
    Measure.pi fun _ : Fin 10 ↦ InformationTheory.complexGaussian1D 0 rAB
  let ν_est : Measure (Fin 3 → ℂ) :=
    properComplexGaussianMeasure 0 (estimateJointCov ρ 1 2 1 1 1 risF σBarSq)
  let Ω := (ℂ × ℂ) × ((Fin 10 → ℂ) × (Fin 3 → ℂ))
  let μ : Measure Ω := (ν_ab.prod ν_ae).prod (ν_G.prod ν_est)
  have hprob_μ : IsProbabilityMeasure μ := inferInstance
  let h_ab : Ω → ℂ := fun ω ↦ ω.1.1
  let h_ae : Ω → ℂ := fun ω ↦ ω.1.2
  let G : Fin 10 → Ω → ℂ := fun l ω ↦ ω.2.1 l
  let G_ab : Ω → ℂ := fun ω ↦ ω.2.2 0
  let G_ba : Ω → ℂ := fun ω ↦ ω.2.2 1
  let G_ae : Ω → ℂ := fun ω ↦ ω.2.2 2
  have hmp1 := MeasureTheory.measurePreserving_fst (μ := ν_ab.prod ν_ae) (ν := ν_G.prod ν_est)
  have hmp2 := MeasureTheory.measurePreserving_snd (μ := ν_ab.prod ν_ae) (ν := ν_G.prod ν_est)
  have hhab_law : HasLaw h_ab ν_ab μ := by
    have hm := (MeasureTheory.measurePreserving_fst (μ := ν_ab) (ν := ν_ae)).comp hmp1
    exact ⟨hm.measurable.aemeasurable, hm.map_eq⟩
  have hhae_law : HasLaw h_ae ν_ae μ := by
    have hm := (MeasureTheory.measurePreserving_snd (μ := ν_ab) (ν := ν_ae)).comp hmp1
    exact ⟨hm.measurable.aemeasurable, hm.map_eq⟩
  have hmp_G := (MeasureTheory.measurePreserving_fst (μ := ν_G) (ν := ν_est)).comp hmp2
  have hG_law : ∀ l : Fin 10, HasLaw (G l) (InformationTheory.complexGaussian1D 0 rAB) μ :=
    fun l ↦ by
      have hm := (measurePreserving_eval
        (fun _ : Fin 10 ↦ InformationTheory.complexGaussian1D 0 rAB) l).comp hmp_G
      exact ⟨hm.measurable.aemeasurable, hm.map_eq⟩
  have hG_indep : iIndepFun G μ := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun l ↦ (hG_law l).aemeasurable)]
    simp_rw [(hG_law _).map_eq]
    exact hmp_G.map_eq
  have hest_mp := (MeasureTheory.measurePreserving_snd (μ := ν_G) (ν := ν_est)).comp hmp2
  have hest_law : HasLaw (fun ω ↦ ![G_ab ω, G_ba ω, G_ae ω]) ν_est μ := by
    have heq : (fun ω : Ω ↦ ![G_ab ω, G_ba ω, G_ae ω]) = fun ω ↦ ω.2.2 := by
      ext ω i; fin_cases i <;> rfl
    rw [heq]
    exact ⟨hest_mp.measurable.aemeasurable, hest_mp.map_eq⟩
  have hskr_rv : 0 < skrLowerBoundRV 2 G_ab G_ba G_ae μ := by
    rw [theorem1_skrLowerBound 2 hρ_abs zero_le_one (by norm_num) zero_le_one zero_le_one
      zero_le_one hrisF_nn hσBar_pos hest_law, ← skrLowerBoundClosedForm_def]
    exact hskr_pos
  have hleak_pos : 0 < (mutualInfoRV G_ab G_ae μ).toReal / Real.log 2 := by
    have hpair_law : HasLaw (fun ω : Ω ↦ (G_ab ω, G_ae ω))
        (properComplexGaussianScalarPairLaw 0 0 (covABE ρ 1 2 1 1 1 risF σBarSq)) μ := by
      have hm : Measurable (fun g : Fin 3 → ℂ ↦ (g 0, g 2)) :=
        (measurable_pi_apply 0).prodMk (measurable_pi_apply 2)
      refine ⟨hm.comp_aemeasurable hest_mp.measurable.aemeasurable, ?_⟩
      change μ.map ((fun g : Fin 3 → ℂ ↦ (g 0, g 2)) ∘ (Prod.snd ∘ Prod.snd)) = _
      rw [← Measure.map_map hm hest_mp.measurable, hest_mp.map_eq]
      exact map_pair02_estimateJointCov hρ_abs zero_le_one (by norm_num) zero_le_one zero_le_one
        zero_le_one hrisF_nn hσBar_pos.le
    rw [corollary3_secrecyLeakage hρ_abs zero_le_one (by norm_num) zero_le_one zero_le_one
      zero_le_one hrisF_nn hσBar_pos hpair_law]
    have hcross_pos : 0 < (rhoABAE ρ 1 2 1 1 1 risF) ^ 2 := by
      rw [rhoABAE_def]
      have h1 : 0 < Real.sqrt (1 * 2) := Real.sqrt_pos.mpr (by norm_num)
      have h2 : 0 ≤ 1 * Real.sqrt (1 * 1) * risF := by positivity
      exact sq_pos_of_pos (mul_pos hρ_pos (by linarith))
    have hdet_pos := covABE_det_re_pos hρ_abs zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
      zero_le_one zero_le_one zero_le_one hrisF_nn hσBar_pos
    have hden_pos : 0 < rhoABTilde 1 1 1 risF σBarSq * rhoAETilde 2 1 1 risF σBarSq :=
      mul_pos (rhoABTilde_pos zero_le_one zero_le_one zero_le_one hrisF_nn hσBar_pos)
        (rhoAETilde_pos (by norm_num) zero_le_one zero_le_one hrisF_nn hσBar_pos)
    have harg_pos : 0 < 1 - (rhoABAE ρ 1 2 1 1 1 risF) ^ 2 /
        (rhoABTilde 1 1 1 risF σBarSq * rhoAETilde 2 1 1 risF σBarSq) := by
      rw [sub_pos, div_lt_one hden_pos]; linarith
    have harg_lt1 : 1 - (rhoABAE ρ 1 2 1 1 1 risF) ^ 2 /
        (rhoABTilde 1 1 1 risF σBarSq * rhoAETilde 2 1 1 risF σBarSq) < 1 :=
      sub_lt_self 1 (div_pos hcross_pos hden_pos)
    exact neg_pos.mpr (Real.logb_neg (by norm_num) harg_pos harg_lt1)
  have hwiretap_zero : keylessWiretapSecrecyRate μ h_ab h_ae 10 (1 / 10) = 0 :=
    keylessWiretapSecrecyRate_eq_zero_of_le hhab_law hhae_law (by norm_num) (by norm_num)
      (by norm_num)
  have herg_pos : 0 < ergodicOpportunisticRate μ 10 G 10 (1 / 10) :=
    ergodicOpportunisticRate_pos (by norm_num) hG_law (by linarith) (by norm_num) (by norm_num)
  have hsec_erg : 0 < secrecyRate 100 20 (effectiveSKR p₀ 4 2)
      (ergodicOpportunisticRate μ 10 G 10 (1 / 10)) :=
    secrecyRate_pos (by norm_num) (by norm_num) heskr_pos herg_pos
  exact ⟨hfeas, hR_pd, hR_pd.posSemidef, hrisF_gt2, hρ_pos, hρ_lt1, hcov_pd, hskr_pos,
    hkey_pos, heskr_pos, hasym_pos, hsec_asym, Ω, inferInstance, μ, hprob_μ, h_ab, h_ae,
    G_ab, G_ba, G_ae, G, hhab_law, hhae_law, hG_indep, hG_law, hest_law, hskr_rv,
    hleak_pos, hwiretap_zero, hsec_erg⟩

end JointNonVacuity

end Papers.arxiv_2409_15303
