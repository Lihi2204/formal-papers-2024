module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra, "Robust
   Q-Learning under Corrupted Rewards", arXiv:2409.03237 (v1), https://arxiv.org/abs/2409.03237.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2409_03237.ErrorDecomp
public import Papers.arxiv_2409_03237.NoiseBound
public import Papers.arxiv_2409_03237.TrimmedMean

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite-Time Convergence of $\varepsilon$-Robust Synchronous Q-Learning

Formalizes the adversarial corruption bound, finite-time convergence theorem, heavy-tailed reward
extension, and Case-I burn-in counterexample from Section 5 (`\label{sec:proof}`) and Section 6
(`\label{sec:unboundedrewards}`) of Maity and Mitra (`arXiv:2409.03237v1`):

## Main declarations

* `Papers.«arxiv-2409.03237».tBurn`, `Papers.«arxiv-2409.03237».advBurnConst`,
  `Papers.«arxiv-2409.03237».lemma_adversarialbnd`: effective burn-in threshold and high-probability
  bound on the cumulative discounted reward estimation error $A_{2,t}$ (`Lemma 5`).
* `Papers.«arxiv-2409.03237».ind_bound_of_noise_adv`,
  `Papers.«arxiv-2409.03237».rate_bound_of_stepSize`: deterministic telescoping induction and
  step-size rate simplification.
* `Papers.«arxiv-2409.03237».theorem_main_result_unbounded`,
  `Papers.«arxiv-2409.03237».theorem_main_result_bounded`: high-probability finite-time
  $\ell_\infty$ convergence of $\varepsilon$-robust synchronous Q-learning under finite-variance
  unbounded rewards (`Section 6`) and bounded rewards (`Theorem 4`).
* `Papers.«arxiv-2409.03237».errata_eqn_errbnd_counterexample`: 1-state, 1-action counterexample
  to the $3 \alpha \bar{r} T_{\lim}$ off-by-one bound in Eq. `(19)` (`\label{eqn:Errbnd}`).

## Source correspondence

* Section 5 (`\label{sec:proof}`), `Lemma 5` (`\label{lemma:adversarialbnd}`): `tBurn`,
  `advBurnConst`, `lemma_adversarialbnd`.
* Section 5 (`\label{sec:proof}`), `Theorem 4` (`\label{theorem:theoremmainresult}`):
  `ind_bound_of_noise_adv`, `rate_bound_of_stepSize`, `theorem_main_result_bounded`.
* Section 6 (`\label{sec:unboundedrewards}`): `theorem_main_result_unbounded`.

## Implementation notes

* Eq. `(19)` (`\label{eqn:Errbnd}`, `main.tex:533-537`): the sum
  $\sum_{k=0}^{T_{\lim}} \alpha (1 - \alpha)^{t - k} \mathcal{E}_k(s, a)$ contains $T_{\lim} + 1$
  terms rather than $T_{\lim}$ terms, so its upper bound is $3 \alpha \bar{r} (T_{\lim} + 1)$
  rather than $3 \alpha \bar{r} T_{\lim}$ (`errata_eqn_errbnd_counterexample`).
* `Lemma 5` (`\label{lemma:adversarialbnd}`, `main.tex:514-568`): ensuring both
  $\zeta = 8\varepsilon + 24\log(4/\delta_1)/M < 1/2$ in `Algorithm 1` for all
  $\varepsilon \in [0, 1/16)$ and $T_{\mathrm{burn}} + 1 \le T$ requires splitting at
  `tBurn ε δ₁` and using the burn-in factor `advBurnConst ε`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology MeasureTheory
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2409_03237

/-! ### Section 5: Adversarial Corruption Bound (`Lemma 5`, `\label{lemma:adversarialbnd}`) -/

section AdversarialBound

/-- Effective burn-in threshold ensuring both $t \ge T_{\lim}(\delta_1) + 1$ and the trimming
condition $\zeta = 8\varepsilon + 24\log(4/\delta_1)/(2\lfloor(t+1)/2\rfloor) < 1/2$ for all
$t \ge T_{\mathrm{burn}}(\varepsilon, \delta_1) + 1$. -/
@[expose] def tBurn (ε δ₁ : ℝ) : ℕ :=
  max (tLim δ₁) (Nat.ceil (24 * Real.log (4 / δ₁) / (1 / 2 - 8 * ε)) + 2)

/-- Definitional unfolding of `tBurn`. -/
lemma tBurn_def (ε δ₁ : ℝ) :
    tBurn ε δ₁ = max (tLim δ₁) (Nat.ceil (24 * Real.log (4 / δ₁) / (1 / 2 - 8 * ε)) + 2) := rfl

/-- Explicit burn-in constant $4 \sqrt{104 / (1 - 16\varepsilon)} + 2$ appearing in Lemma 5. -/
@[expose] def advBurnConst (ε : ℝ) : ℝ :=
  4 * Real.sqrt (104 / (1 - 16 * ε)) + 2

/-- Definitional unfolding of `advBurnConst`. -/
lemma advBurnConst_def (ε : ℝ) :
    advBurnConst ε = 4 * Real.sqrt (104 / (1 - 16 * ε)) + 2 := rfl

private lemma tBurn_props {ε δ₁ : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 16) (hδ₀ : 0 < δ₁) (hδ₁ : δ₁ < 1) :
    (tBurn ε δ₁ : ℝ) + 1 ≤ 52 * Real.log (4 / δ₁) / (1 - 16 * ε) ∧
    ∀ t, tBurn ε δ₁ + 1 ≤ t →
      tLim δ₁ + 1 ≤ t ∧ trimZeta ε δ₁ (2 * ((t + 1) / 2)) < 1 / 2 := by
  set L : ℝ := Real.log (4 / δ₁)
  have h4 : 4 < 4 / δ₁ := by rw [lt_div_iff₀ hδ₀]; linarith
  have hL : 1 < L := by
    dsimp only [L]; rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact Real.exp_one_lt_three.trans (by linarith)
  have h16 : 0 < 1 - 16 * ε := by linarith
  have hden : 0 < 1 / 2 - 8 * ε := by linarith
  set M₀ : ℕ := Nat.ceil (24 * L / (1 / 2 - 8 * ε))
  have htlim_le : tLim δ₁ ≤ M₀ := by
    rw [tLim_def]; refine Nat.ceil_mono ?_; rw [le_div_iff₀ hden]; nlinarith
  have htburn_eq : tBurn ε δ₁ = M₀ + 2 :=
    (tBurn_def ε δ₁).trans (max_eq_right (Nat.le_add_right_of_le htlim_le))
  refine ⟨?_, ?_⟩
  · have hceil_lt : (M₀ : ℝ) < 24 * L / (1 / 2 - 8 * ε) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hrew1 : 24 * L / (1 / 2 - 8 * ε) = 48 * L / (1 - 16 * ε) := by
      field_simp [hden.ne', h16.ne']; ring
    have h4_le : 4 ≤ 4 * L / (1 - 16 * ε) := by rw [le_div_iff₀ h16]; nlinarith
    have hsplit52 : 48 * L / (1 - 16 * ε) + 4 * L / (1 - 16 * ε) = 52 * L / (1 - 16 * ε) := by
      ring
    have hcast : (tBurn ε δ₁ : ℝ) + 1 = (M₀ : ℝ) + 3 := by rw [htburn_eq]; push_cast; ring
    linarith
  · intro t ht; rw [htburn_eq] at ht; refine ⟨by omega, ?_⟩; rw [trimZeta_def]
    have hdiv_spec : 2 * ((t + 1) / 2) + (t + 1) % 2 = t + 1 := Nat.div_add_mod (t + 1) 2
    have hmod_lt : (t + 1) % 2 < 2 := Nat.mod_lt (t + 1) (by decide)
    have ht_le_2m : t ≤ 2 * ((t + 1) / 2) := by omega
    have hM_le : 24 * L / (1 / 2 - 8 * ε) ≤ (M₀ : ℝ) := Nat.le_ceil _
    have hm_ge : (M₀ : ℝ) + 3 ≤ ((2 * ((t + 1) / 2) : ℕ) : ℝ) := by
      have hnat : M₀ + 3 ≤ 2 * ((t + 1) / 2) := by omega
      exact_mod_cast hnat
    have hm_gt : 24 * L / (1 / 2 - 8 * ε) < ((2 * ((t + 1) / 2) : ℕ) : ℝ) := by linarith
    have hm_pos : (0 : ℝ) < ((2 * ((t + 1) / 2) : ℕ) : ℝ) := by
      have : 0 < 24 * L / (1 / 2 - 8 * ε) := by positivity
      linarith
    have hfrac_lt : 24 * Real.log (4 / δ₁) / ((2 * ((t + 1) / 2) : ℕ) : ℝ) < 1 / 2 - 8 * ε := by
      rw [div_lt_iff₀ hm_pos]
      have hmul := (div_lt_iff₀ hden).mp hm_gt
      dsimp only [L] at hmul
      linarith
    linarith

private lemma sum_inv_sqrt_Ioc_le (n : ℕ) :
    ∑ k ∈ Finset.Ioc 0 n, (1 / Real.sqrt (k : ℝ)) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le n)]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsucc_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsq_pos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hsucc_pos
    have hprod : 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) ≤ 2 * (n : ℝ) + 1 := by
      have h1 : (2 * Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) ^ 2 ≤
          (2 * (n : ℝ) + 1) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hsucc_pos.le, Real.sq_sqrt hn_nn]; push_cast; nlinarith
      nlinarith [Real.sqrt_nonneg ((n + 1 : ℕ) : ℝ), Real.sqrt_nonneg (n : ℝ)]
    have hstep : 2 * Real.sqrt (n : ℝ) + 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      rw [← sub_nonneg]
      have hrew : 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) -
          (2 * Real.sqrt (n : ℝ) + 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) =
          (2 * ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) - 1) /
            Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        field_simp [hsq_pos.ne']; rw [Real.sq_sqrt hsucc_pos.le]; ring
      rw [hrew]; refine div_nonneg ?_ hsq_pos.le; push_cast at hprod ⊢; linarith
    linarith

private lemma sum_inv_sqrt_Icc_le {a t T : ℕ} (htT : t ≤ T) :
    ∑ k ∈ Finset.Icc (a + 1) t, (1 / Real.sqrt (k : ℝ)) ≤ 2 * Real.sqrt (T : ℝ) := by
  have hsub : Finset.Icc (a + 1) t ⊆ Finset.Ioc 0 t := fun k hk ↦ by
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk ⊢; exact ⟨by omega, hk.2⟩
  calc ∑ k ∈ Finset.Icc (a + 1) t, (1 / Real.sqrt (k : ℝ))
      ≤ ∑ k ∈ Finset.Ioc 0 t, (1 / Real.sqrt (k : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ 2 * Real.sqrt (t : ℝ) := sum_inv_sqrt_Ioc_le t
    _ ≤ 2 * Real.sqrt (T : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast htT)) (by norm_num)

private lemma lemma_adversarialbnd_Icc_zero {S A Ω : Type*}
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : S → A → ℝ) {α ε δ rBar : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 16)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hr : 0 ≤ rBar) (hR : ∀ s a, |R s a| ≤ rBar)
    {T : ℕ} (hT : 1 ≤ T) {rClean yObs : ℕ → Ω → S → A → ℝ}
    (hr_indep : ∀ s a, iIndepFun (fun k ω ↦ rClean k ω s a) μ)
    (hr_ident : ∀ k s a, IdentDistrib (fun ω ↦ rClean k ω s a) (fun ω ↦ rClean 0 ω s a) μ μ)
    (hr_mem : ∀ s a, MemLp (fun ω ↦ rClean 0 ω s a) 2 μ)
    (hr_mean : ∀ s a, ∫ ω, rClean 0 ω s a ∂μ = R s a)
    (hr_var : ∀ s a, variance (fun ω ↦ rClean 0 ω s a) μ ≤ rBar ^ 2)
    (hcont : ∀ ω, IsStrongContamination ε
      (fun k s a ↦ rClean k ω s a) (fun k s a ↦ yObs k ω s a)) :
    let δ₁ := deltaOne δ (Fintype.card S) (Fintype.card A) T
    let rEst := fun k ω s a ↦ robustRewardEst trimMeanConst rBar ε δ₁ (fun j ↦ yObs j ω s a) k
    let bound := advBurnConst ε * α * trimMeanConst * rBar *
      Real.sqrt ((T : ℝ) *
        Real.log (8 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / δ)) +
      trimMeanConst * rBar * Real.sqrt ε
    μ.real {ω | ∃ t ∈ Finset.Icc 0 T,
      bound < advTermA2 α (fun k ↦ rewardErrVec R (rEst k ω)) t} ≤ δ / 2 := by
  intro δ₁ rEst bound
  set C := trimMeanConst
  have hC1 : 1 ≤ C := one_le_trimMeanConst
  have hC0 : 0 ≤ C := by linarith
  have h1α₀ : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hSAT_ge : (1 : ℝ) ≤ (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos)
        (by exact_mod_cast Fintype.card_pos)) hT_ge1
  have hd1_pos : 0 < δ₁ := by dsimp only [δ₁]; rw [deltaOne_def]; positivity
  have hd1_lt : δ₁ < 1 := by
    dsimp only [δ₁]; rw [deltaOne_def, div_lt_one (by positivity)]; linarith
  have hd1_le : δ₁ ≤ 4 := by linarith
  have hratio_eq : 4 / δ₁ = 8 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / δ := by
    dsimp only [δ₁]; rw [deltaOne_def]
    field_simp [hδ₀.ne', hS_pos.ne', hA_pos.ne', hT_pos.ne']; ring
  set L : ℝ := Real.log (8 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / δ)
  have hL_eq : Real.log (4 / δ₁) = L := by rw [hratio_eq]
  have harg_ge8 : 8 ≤ 8 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / δ := by
    rw [le_div_iff₀ hδ₀]; linarith
  have hL_gt2 : 2 < L := by
    dsimp only [L]; rw [Real.lt_log_iff_exp_lt (by linarith)]
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show Real.exp 2 < 8 by rw [h2]; nlinarith [Real.exp_pos 1]]
  obtain ⟨htburn_le, htburn_tail⟩ := tBurn_props hε₀ hε₁ hd1_pos hd1_lt
  rw [hL_eq] at htburn_le
  have h16 : 0 < 1 - 16 * ε := by linarith
  have herr_all : ∀ k ω s a, |rewardErrVec R (rEst k ω) (s, a)| ≤ 4 * C * rBar := by
    intro k ω s a; rw [rewardErrVec_apply]
    have h1 := abs_robustRewardEst_le hC1 hr hd1_pos hd1_le hε₀ (by linarith)
      (fun j ↦ yObs j ω s a) k
    have h2 := hR s a
    have h3 : rBar ≤ C * rBar := le_mul_of_one_le_left hr hC1
    exact (abs_sub _ _).trans (by linarith)
  let I_tail : Finset ℕ := (Finset.Icc 1 T).filter (fun t ↦ tBurn ε δ₁ + 1 ≤ t)
  let badEvent : ℕ → S × A → Set Ω := fun t sa ↦
    {ω | C * rBar * (Real.sqrt ε + Real.sqrt (Real.log (4 / δ₁) / (t : ℝ))) <
      |trimMeanHistory ε δ₁ (fun k ↦ yObs k ω sa.1 sa.2) t - R sa.1 sa.2|}
  let badAll : Set Ω := ⋃ t ∈ I_tail, ⋃ sa : S × A, badEvent t sa
  have hsub_bad : {ω | ∃ t ∈ Finset.Icc 0 T,
      bound < advTermA2 α (fun k ↦ rewardErrVec R (rEst k ω)) t} ⊆ badAll := by
    intro ω ⟨t, ht, hgt⟩; by_contra hnot; refine not_lt.mpr ?_ hgt
    rw [advTermA2_def, pi_norm_le_iff_of_nonneg (by dsimp only [bound, advBurnConst]; positivity)]
    intro sa
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mem_Icc] at ht ⊢
    have hsum_range_le : ∀ n,
        |∑ k ∈ Finset.range n, α * (1 - α) ^ (t - k) * rewardErrVec R (rEst k ω) sa| ≤
          4 * α * C * rBar * (n : ℝ) := fun n ↦ by
      calc |∑ k ∈ Finset.range n, α * (1 - α) ^ (t - k) * rewardErrVec R (rEst k ω) sa|
          ≤ ∑ _k ∈ Finset.range n, α * 1 * (4 * C * rBar) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg hα₀.le, abs_of_nonneg (pow_nonneg h1α₀ _)]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ h1α₀ (by linarith)) hα₀.le)
              (herr_all k ω sa.1 sa.2) (abs_nonneg _) (by positivity)
        _ = 4 * α * C * rBar * (n : ℝ) := by simp; ring
    by_cases ht_burn : t ≤ tBurn ε δ₁
    · have ht_succ_le :
          (t : ℝ) + 1 ≤ Real.sqrt (104 / (1 - 16 * ε)) * Real.sqrt ((T : ℝ) * L) := by
        have h1 : (t : ℝ) + 1 ≤ 52 * L / (1 - 16 * ε) :=
          ((by exact_mod_cast Nat.succ_le_succ ht_burn :
            (t : ℝ) + 1 ≤ (tBurn ε δ₁ : ℝ) + 1)).trans htburn_le
        have h2 : (t : ℝ) + 1 ≤ 2 * (T : ℝ) := by
          have : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht.2
          linarith
        have h3 : ((t : ℝ) + 1) ^ 2 ≤
            (Real.sqrt (104 / (1 - 16 * ε)) * Real.sqrt ((T : ℝ) * L)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
          have hrhs : (52 * L / (1 - 16 * ε)) * (2 * (T : ℝ)) =
              104 / (1 - 16 * ε) * ((T : ℝ) * L) := by ring
          linarith
        have hB_pos : 0 < Real.sqrt (104 / (1 - 16 * ε)) * Real.sqrt ((T : ℝ) * L) := by positivity
        nlinarith [sq_nonneg (Real.sqrt (104 / (1 - 16 * ε)) * Real.sqrt ((T : ℝ) * L) -
          ((t : ℝ) + 1))]
      calc |∑ k ∈ Finset.range (t + 1), α * (1 - α) ^ (t - k) * rewardErrVec R (rEst k ω) sa|
          ≤ 4 * α * C * rBar * ((t : ℝ) + 1) := by simpa using hsum_range_le (t + 1)
        _ ≤ 4 * α * C * rBar * (Real.sqrt (104 / (1 - 16 * ε)) * Real.sqrt ((T : ℝ) * L)) := by
            gcongr
        _ ≤ bound := by
            dsimp only [bound, advBurnConst, L]
            have hnn :
                0 ≤ 2 * α * C * rBar * Real.sqrt ((T : ℝ) * L) + C * rBar * Real.sqrt ε := by
              positivity
            dsimp only [L] at hnn; linarith
    · push Not at ht_burn
      have herr_tail : ∀ k, tBurn ε δ₁ + 1 ≤ k → k ≤ t →
          |rewardErrVec R (rEst k ω) sa| ≤ C * rBar * (Real.sqrt (L / (k : ℝ)) + Real.sqrt ε) := by
        intro k hk1 hk2
        have hk_mem : k ∈ I_tail :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hk2.trans ht.2⟩, hk1⟩
        have hnot_k : ω ∉ badEvent k sa := fun hmem ↦ hnot
          (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk_mem, Set.mem_iUnion.mpr ⟨sa, hmem⟩⟩⟩)
        simp only [badEvent, Set.mem_ofPred_eq, not_lt, hratio_eq] at hnot_k
        have htlim_k : tLim δ₁ + 1 ≤ k := (htburn_tail k hk1).1
        have htrim_abs : |trimMeanHistory ε δ₁ (fun j ↦ yObs j ω sa.1 sa.2) k| ≤
            rewardThreshold trimMeanConst rBar ε δ₁ k := by
          rw [rewardThreshold_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), hratio_eq]
          have htri := abs_add_le
            (trimMeanHistory ε δ₁ (fun j ↦ yObs j ω sa.1 sa.2) k - R sa.1 sa.2) (R sa.1 sa.2)
          rw [sub_add_cancel] at htri; have hRsa := hR sa.1 sa.2
          change |trimMeanHistory ε δ₁ (fun j ↦ yObs j ω sa.1 sa.2) k - R sa.1 sa.2| ≤
            trimMeanConst * rBar * (Real.sqrt ε + Real.sqrt (L / (k : ℝ))) at hnot_k
          linarith
        have hrEst_eq :
            rEst k ω sa.1 sa.2 = trimMeanHistory ε δ₁ (fun j ↦ yObs j ω sa.1 sa.2) k := by
          dsimp only [rEst]
          simp only [robustRewardEst_def, thresholdReward_def, gt_iff_lt, not_lt.mpr htrim_abs,
            ↓reduceIte]
        rw [rewardErrVec_apply, hrEst_eq]; linarith
      have hsplit : Finset.range (t + 1) =
          Finset.range (tBurn ε δ₁ + 1) ∪ Finset.Icc (tBurn ε δ₁ + 1) t := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.range (tBurn ε δ₁ + 1)) (Finset.Icc (tBurn ε δ₁ + 1) t) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2; omega
      have hpart1 : |∑ k ∈ Finset.range (tBurn ε δ₁ + 1),
            α * (1 - α) ^ (t - k) * rewardErrVec R (rEst k ω) sa| ≤
          4 * Real.sqrt (104 / (1 - 16 * ε)) * α * C * rBar * Real.sqrt ((T : ℝ) * L) := by
        have htburn_sqrt :
            (tBurn ε δ₁ : ℝ) + 1 ≤ Real.sqrt (104 / (1 - 16 * ε)) * Real.sqrt ((T : ℝ) * L) := by
          have ht_ge_burn : (tBurn ε δ₁ : ℝ) + 1 ≤ (T : ℝ) := by
            exact_mod_cast (Nat.succ_le_of_lt ht_burn).trans ht.2
          have hsq : ((tBurn ε δ₁ : ℝ) + 1) ^ 2 ≤
              (Real.sqrt (104 / (1 - 16 * ε)) * Real.sqrt ((T : ℝ) * L)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            have hprod := mul_le_mul htburn_le ht_ge_burn (by positivity) (by positivity)
            have hrhs :
                (52 * L / (1 - 16 * ε)) * (T : ℝ) ≤ 104 / (1 - 16 * ε) * ((T : ℝ) * L) := by
              have hnn : 0 ≤ (T : ℝ) * L / (1 - 16 * ε) := by positivity
              have heq :
                  104 / (1 - 16 * ε) * ((T : ℝ) * L) - (52 * L / (1 - 16 * ε)) * (T : ℝ) =
                  52 * ((T : ℝ) * L / (1 - 16 * ε)) := by ring
              linarith
            linarith
          have hB_pos : 0 < Real.sqrt (104 / (1 - 16 * ε)) * Real.sqrt ((T : ℝ) * L) := by
            positivity
          nlinarith [sq_nonneg (Real.sqrt (104 / (1 - 16 * ε)) * Real.sqrt ((T : ℝ) * L) -
            ((tBurn ε δ₁ : ℝ) + 1))]
        calc |∑ k ∈ Finset.range (tBurn ε δ₁ + 1),
              α * (1 - α) ^ (t - k) * rewardErrVec R (rEst k ω) sa|
            ≤ 4 * α * C * rBar * ((tBurn ε δ₁ : ℝ) + 1) := by
              simpa using hsum_range_le (tBurn ε δ₁ + 1)
          _ ≤ 4 * α * C * rBar * (Real.sqrt (104 / (1 - 16 * ε)) * Real.sqrt ((T : ℝ) * L)) := by
              gcongr
          _ = 4 * Real.sqrt (104 / (1 - 16 * ε)) * α * C * rBar * Real.sqrt ((T : ℝ) * L) := by
              ring
      have hpart2 : |∑ k ∈ Finset.Icc (tBurn ε δ₁ + 1) t,
            α * (1 - α) ^ (t - k) * rewardErrVec R (rEst k ω) sa| ≤
          2 * α * C * rBar * Real.sqrt ((T : ℝ) * L) + C * rBar * Real.sqrt ε := by
        calc |∑ k ∈ Finset.Icc (tBurn ε δ₁ + 1) t,
              α * (1 - α) ^ (t - k) * rewardErrVec R (rEst k ω) sa|
            ≤ ∑ k ∈ Finset.Icc (tBurn ε δ₁ + 1) t,
                α * (1 - α) ^ (t - k) * (C * rBar * (Real.sqrt (L / (k : ℝ)) + Real.sqrt ε)) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
              simp only [Finset.mem_Icc] at hk
              rw [abs_mul, abs_mul, abs_of_nonneg hα₀.le, abs_of_nonneg (pow_nonneg h1α₀ _)]
              exact mul_le_mul_of_nonneg_left (herr_tail k hk.1 hk.2)
                (mul_nonneg hα₀.le (pow_nonneg h1α₀ _))
          _ = (α * C * rBar * Real.sqrt L) *
                ∑ k ∈ Finset.Icc (tBurn ε δ₁ + 1) t, (1 - α) ^ (t - k) * (1 / Real.sqrt (k : ℝ)) +
              (α * C * rBar * Real.sqrt ε) *
                ∑ k ∈ Finset.Icc (tBurn ε δ₁ + 1) t, (1 - α) ^ (t - k) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [Real.sqrt_div (by linarith)]; ring
          _ ≤ (α * C * rBar * Real.sqrt L) * (2 * Real.sqrt (T : ℝ)) +
              (α * C * rBar * Real.sqrt ε) * (1 / α) := by
              refine add_le_add ?_ ?_
              · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                calc ∑ k ∈ Finset.Icc (tBurn ε δ₁ + 1) t,
                      (1 - α) ^ (t - k) * (1 / Real.sqrt (k : ℝ))
                    ≤ ∑ k ∈ Finset.Icc (tBurn ε δ₁ + 1) t, (1 / Real.sqrt (k : ℝ)) :=
                      Finset.sum_le_sum fun _ _ ↦ mul_le_of_le_one_left (by positivity)
                        (pow_le_one₀ h1α₀ (by linarith))
                  _ ≤ 2 * Real.sqrt (T : ℝ) := sum_inv_sqrt_Icc_le ht.2
              · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have hsub_r : Finset.Icc (tBurn ε δ₁ + 1) t ⊆ Finset.range (t + 1) := by
                  intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
                calc ∑ k ∈ Finset.Icc (tBurn ε δ₁ + 1) t, (1 - α) ^ (t - k)
                    ≤ ∑ k ∈ Finset.range (t + 1), (1 - α) ^ (t - k) :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub_r fun _ _ _ ↦ pow_nonneg h1α₀ _
                  _ = ∑ m ∈ Finset.range (t + 1), (1 - α) ^ m := by
                      rw [← Finset.sum_range_reflect (fun m ↦ (1 - α) ^ m) (t + 1)]
                      refine Finset.sum_congr rfl fun k hk ↦ ?_
                      have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                      rw [show t + 1 - 1 - k = t - k by omega]
                  _ ≤ 1 / α := geom_sum_le_inv hα₀ hα₁ (t + 1)
          _ = 2 * α * C * rBar * Real.sqrt ((T : ℝ) * L) + C * rBar * Real.sqrt ε := by
              rw [Real.sqrt_mul hT_pos.le]; field_simp [hα₀.ne']
      rw [hsplit, Finset.sum_union hdisj]; refine (abs_add_le _ _).trans ?_
      dsimp only [bound, advBurnConst, L] at hpart1 hpart2 ⊢; linarith
  have hcard_tail : (I_tail.card : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp : (Finset.Icc 1 T).card = T)
  have hbad_eq : badAll = ⋃ t ∈ I_tail, ⋃ sa ∈ (Finset.univ : Finset (S × A)), badEvent t sa := by
    simp [badAll]
  calc μ.real {ω | ∃ t ∈ Finset.Icc 0 T,
        bound < advTermA2 α (fun k ↦ rewardErrVec R (rEst k ω)) t}
      ≤ μ.real badAll := measureReal_mono hsub_bad (measure_ne_top μ _)
    _ = μ.real (⋃ t ∈ I_tail, ⋃ sa ∈ (Finset.univ : Finset (S × A)), badEvent t sa) := by
        rw [hbad_eq]
    _ ≤ ∑ t ∈ I_tail, μ.real (⋃ sa ∈ (Finset.univ : Finset (S × A)), badEvent t sa) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ t ∈ I_tail, ∑ sa ∈ (Finset.univ : Finset (S × A)), μ.real (badEvent t sa) :=
        Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _t ∈ I_tail, ∑ _sa ∈ (Finset.univ : Finset (S × A)), δ₁ := by
        refine Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun sa _ ↦ ?_
        obtain ⟨ht_lim, hζ⟩ := htburn_tail t (Finset.mem_filter.mp ht).2
        have hcont_sa : ∀ ω, ((Finset.range (t + 1)).filter
            (fun k ↦ yObs k ω sa.1 sa.2 ≠ rClean k ω sa.1 sa.2)).card ≤ ⌊ε * (t + 1 : ℝ)⌋₊ :=
          fun ω ↦ (Finset.card_le_card fun k hk ↦ by
            simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, sa.1, sa.2, hk.2⟩).trans
            (hcont ω t)
        have hprob := trimMeanHistory_high_prob hε₀ hε₁ hd1_pos hd1_lt hr ht_lim hζ
          (hr_indep sa.1 sa.2) (fun k ↦ hr_ident k sa.1 sa.2) (hr_mem sa.1 sa.2)
          (hr_var sa.1 sa.2) hcont_sa
        simpa only [badEvent, hr_mean sa.1 sa.2] using hprob
    _ = (I_tail.card : ℝ) * (((Fintype.card S * Fintype.card A : ℕ) : ℝ) * δ₁) := by
        simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_prod]
    _ ≤ (T : ℝ) * (((Fintype.card S * Fintype.card A : ℕ) : ℝ) * δ₁) := by gcongr
    _ = δ / 2 := by
        rw [Nat.cast_mul]; dsimp only [δ₁]; rw [deltaOne_def]
        field_simp [hS_pos.ne', hA_pos.ne', hT_pos.ne']

/-- **Lemma 5** (`\label{lemma:adversarialbnd}` of `arXiv:2409.03237v1`): with probability at least
$1 - \delta / 2$, simultaneously for all $t \in \{1, \dots, T\}$,
$A_{2,t} \le C_{\mathrm{burn}}(\varepsilon) \alpha C \bar{r}
\sqrt{T \log\left(\frac{8 |\mathcal{S}| |\mathcal{A}| T}{\delta}\right)} +
C \bar{r} \sqrt{\varepsilon}$, where $C = \mathrm{trimMeanConst}$. -/
theorem lemma_adversarialbnd {S A Ω : Type*}
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : S → A → ℝ) {α ε δ rBar : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 16)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hr : 0 ≤ rBar) (hR : ∀ s a, |R s a| ≤ rBar)
    {T : ℕ} (hT : 1 ≤ T) {rClean yObs : ℕ → Ω → S → A → ℝ}
    (hr_indep : ∀ s a, iIndepFun (fun k ω ↦ rClean k ω s a) μ)
    (hr_ident : ∀ k s a, IdentDistrib (fun ω ↦ rClean k ω s a) (fun ω ↦ rClean 0 ω s a) μ μ)
    (hr_mem : ∀ s a, MemLp (fun ω ↦ rClean 0 ω s a) 2 μ)
    (hr_mean : ∀ s a, ∫ ω, rClean 0 ω s a ∂μ = R s a)
    (hr_var : ∀ s a, variance (fun ω ↦ rClean 0 ω s a) μ ≤ rBar ^ 2)
    (hcont : ∀ ω, IsStrongContamination ε
      (fun k s a ↦ rClean k ω s a) (fun k s a ↦ yObs k ω s a)) :
    let δ₁ := deltaOne δ (Fintype.card S) (Fintype.card A) T
    let rEst := fun k ω s a ↦ robustRewardEst trimMeanConst rBar ε δ₁ (fun j ↦ yObs j ω s a) k
    let bound := advBurnConst ε * α * trimMeanConst * rBar *
      Real.sqrt ((T : ℝ) *
        Real.log (8 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / δ)) +
      trimMeanConst * rBar * Real.sqrt ε
    μ.real {ω | ∃ t ∈ Finset.Icc 1 T,
      bound < advTermA2 α (fun k ↦ rewardErrVec R (rEst k ω)) t} ≤ δ / 2 := by
  intro δ₁ rEst bound
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans
    (lemma_adversarialbnd_Icc_zero R hα₀ hα₁ hε₀ hε₁ hδ₀ hδ₁ hr hR hT
      hr_indep hr_ident hr_mem hr_mean hr_var hcont)
  intro ω ⟨t, ht, hgt⟩
  simp only [Finset.mem_Icc] at ht
  exact ⟨t, Finset.mem_Icc.mpr ⟨Nat.zero_le t, ht.2⟩, hgt⟩

end AdversarialBound

/-! ### Section 6: Main Convergence Theorems (`Theorem 4` & `Section 6`) -/

section MainTheorem

/-- Deterministic telescoping induction (Eq. `(23)`–`(24)` of `arXiv:2409.03237v1`):
if $A_{1,t} + A_{2,t} \le W$ for all $0 \le t \le T$, then for every $0 \le t \le T$,
$d_t \le (1 - \alpha(1 - \gamma))^t d_0 + \frac{W}{1 - \gamma}$. -/
theorem ind_bound_of_noise_adv {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (R : S → A → ℝ) {γ α W : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hW : 0 ≤ W)
    (sNext : ℕ → S → A → S) (rEst : ℕ → S → A → ℝ) (Q : ℕ → S × A → ℝ)
    (hQ : ∀ t, Q (t + 1) = robustQStep γ α (sNext t) (rEst t) (Q t)) {T : ℕ}
    (hWA : ∀ t ∈ Finset.Icc 0 T,
      noiseTermA1 α (fun k ↦ noiseErrVec P γ (sNext k) (Q k)) t +
        advTermA2 α (fun k ↦ rewardErrVec R (rEst k)) t ≤ W)
    (t : ℕ) (ht : t ≤ T) :
    ‖Q t - optQValue P R hγ₀ hγ₁‖ ≤
      (1 - α * (1 - γ)) ^ t * ‖Q 0 - optQValue P R hγ₀ hγ₁‖ + W / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h1α₀ : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  let d : ℕ → ℝ := fun k ↦ ‖Q k - optQValue P R hγ₀ hγ₁‖
  induction t using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | t
    · have h0 : 0 ≤ W / (1 - γ) := div_nonneg hW h1γ.le
      change d 0 ≤ (1 - α * (1 - γ)) ^ 0 * d 0 + W / (1 - γ); simp [h0]
    · have htT : t ≤ T := Nat.le_of_succ_le ht
      have hdec := lemma_errordec P R hγ₀ hγ₁ hα₀.le hα₁ sNext rEst Q hQ t
      have hwa := hWA t (Finset.mem_Icc.mpr ⟨Nat.zero_le t, htT⟩)
      have hsum_le : γ * ∑ k ∈ Finset.range (t + 1), α * (1 - α) ^ (t - k) * d k ≤
          (α * γ * ∑ k ∈ Finset.range (t + 1),
            (1 - α) ^ (t - k) * (1 - α * (1 - γ)) ^ k) * d 0 +
          (α * γ * W / (1 - γ)) * ∑ k ∈ Finset.range (t + 1), (1 - α) ^ (t - k) := by
        calc
          γ * ∑ k ∈ Finset.range (t + 1), α * (1 - α) ^ (t - k) * d k
            ≤ γ * ∑ k ∈ Finset.range (t + 1),
                α * (1 - α) ^ (t - k) * ((1 - α * (1 - γ)) ^ k * d 0 + W / (1 - γ)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) hγ₀
              have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              exact mul_le_mul_of_nonneg_left
                (ih k (Nat.lt_succ_of_le hkt) (hkt.trans htT))
                (mul_nonneg hα₀.le (pow_nonneg h1α₀ _))
          _ = (α * γ * ∑ k ∈ Finset.range (t + 1),
                (1 - α) ^ (t - k) * (1 - α * (1 - γ)) ^ k) * d 0 +
              (α * γ * W / (1 - γ)) * ∑ k ∈ Finset.range (t + 1), (1 - α) ^ (t - k) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
                ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have htele : (1 - α) ^ (t + 1) +
          α * γ * ∑ k ∈ Finset.range (t + 1), (1 - α) ^ (t - k) * (1 - α * (1 - γ)) ^ k =
          (1 - α * (1 - γ)) ^ (t + 1) := by
        let a : ℝ := 1 - α; let b : ℝ := 1 - α * (1 - γ)
        let f : ℕ → ℝ := fun k ↦ a ^ (t + 1 - k) * b ^ k
        have hdiff_sum : α * γ * ∑ k ∈ Finset.range (t + 1), a ^ (t - k) * b ^ k =
            ∑ k ∈ Finset.range (t + 1), (f (k + 1) - f k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hsub : t + 1 - k = (t - k) + 1 := by omega
          have hsub2 : t + 1 - (k + 1) = t - k := by omega
          dsimp only [f]; rw [hsub, hsub2, pow_succ', pow_succ']
          have hba : b - a = α * γ := by dsimp only [a, b]; ring
          calc α * γ * (a ^ (t - k) * b ^ k) = (b - a) * (a ^ (t - k) * b ^ k) := by rw [hba]
            _ = a ^ (t - k) * (b ^ k * b) - a ^ (t - k) * a * b ^ k := by ring
            _ = a ^ (t - k) * (b * b ^ k) - a * a ^ (t - k) * b ^ k := by
                rw [mul_comm (b ^ k) b, mul_comm (a ^ (t - k)) a]
        rw [hdiff_sum, Finset.sum_range_sub f (t + 1)]; dsimp only [f, a, b]; simp
      have hgeom : ∑ k ∈ Finset.range (t + 1), (1 - α) ^ (t - k) ≤ 1 / α := by
        have hrew : ∑ k ∈ Finset.range (t + 1), (1 - α) ^ (t - k) =
            ∑ m ∈ Finset.range (t + 1), (1 - α) ^ m := by
          rw [← Finset.sum_range_reflect (fun m ↦ (1 - α) ^ m) (t + 1)]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [show t + 1 - 1 - k = t - k by omega]
        rw [hrew]; exact geom_sum_le_inv hα₀ hα₁ (t + 1)
      have hW_step : (α * γ * W / (1 - γ)) * ∑ k ∈ Finset.range (t + 1), (1 - α) ^ (t - k) + W ≤
          W / (1 - γ) := by
        calc (α * γ * W / (1 - γ)) * ∑ k ∈ Finset.range (t + 1), (1 - α) ^ (t - k) + W
            ≤ (α * γ * W / (1 - γ)) * (1 / α) + W := by gcongr
          _ = W / (1 - γ) := by field_simp [hα₀.ne', h1γ.ne']; ring
      have hd0_nn : 0 ≤ d 0 := norm_nonneg _
      have hcoeff_eq : (1 - α) ^ (t + 1) * d 0 +
          (α * γ * ∑ k ∈ Finset.range (t + 1),
            (1 - α) ^ (t - k) * (1 - α * (1 - γ)) ^ k) * d 0 =
          (1 - α * (1 - γ)) ^ (t + 1) * d 0 := by rw [← add_mul, htele]
      change d (t + 1) ≤ (1 - α * (1 - γ)) ^ (t + 1) * d 0 + W / (1 - γ)
      linarith

/-- Rate simplification at step-size $\alpha = \frac{\log T}{(1 - \gamma) T}$
(`Theorem 4` / Section 5 of `arXiv:2409.03237v1`). -/
theorem rate_bound_of_stepSize {γ rBar δ ε d₀ K : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hr : 0 ≤ rBar) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (_hε₀ : 0 ≤ ε) (hd₀ : 0 ≤ d₀) (hK : 0 ≤ K) {C : ℝ} (hC : 0 ≤ C)
    {cardS cardA T : ℕ} (hS : 1 ≤ cardS) (hA : 1 ≤ cardA) (hT : 3 ≤ T)
    (hstep_lt : Real.log (T : ℝ) / ((1 - γ) * (T : ℝ)) < 1) :
    let α := Real.log (T : ℝ) / ((1 - γ) * (T : ℝ))
    let W := (6 * C * rBar * γ / (1 - γ)) *
        Real.sqrt (2 * α * Real.log (4 * (cardS : ℝ) * (cardA : ℝ) * (T : ℝ) / δ)) +
      K * α * C * rBar *
        Real.sqrt ((T : ℝ) * Real.log (8 * (cardS : ℝ) * (cardA : ℝ) * (T : ℝ) / δ)) +
      C * rBar * Real.sqrt ε
    (1 - α * (1 - γ)) ^ T * d₀ + W / (1 - γ) ≤
      d₀ / (T : ℝ) +
        (9 + K) * C * (rBar / (1 - γ) ^ ((5 : ℝ) / 2)) *
          (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) *
          Real.sqrt (Real.log (8 * (cardS : ℝ) * (cardA : ℝ) * (T : ℝ) / δ)) +
        C * (rBar * Real.sqrt ε / (1 - γ)) := by
  intro α W
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h1γ_le : 1 - γ ≤ 1 := by linarith
  have hT_ge3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hlogT_gt1 : 1 < Real.log (T : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hT_pos]; exact Real.exp_one_lt_three.trans_le hT_ge3
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hprod_eq : α * (1 - γ) = Real.log (T : ℝ) / (T : ℝ) := by
    dsimp only [α]; field_simp [h1γ.ne', hT_pos.ne']
  have hbase_nn : 0 ≤ 1 - α * (1 - γ) := by nlinarith [hstep_lt, h1γ]
  have hdecay : (1 - α * (1 - γ)) ^ T * d₀ ≤ d₀ / (T : ℝ) := by
    have h1 : (1 - α * (1 - γ)) ^ T ≤ (Real.exp (-(α * (1 - γ)))) ^ T :=
      pow_le_pow_left₀ hbase_nn (Real.one_sub_le_exp_neg _) T
    have h2 : (Real.exp (-(α * (1 - γ)))) ^ T = 1 / (T : ℝ) := by
      rw [← Real.exp_nat_mul, hprod_eq]
      have hexp : (T : ℝ) * -(Real.log (T : ℝ) / (T : ℝ)) = -Real.log (T : ℝ) := by
        field_simp [hT_pos.ne']
      rw [hexp, Real.exp_neg, Real.exp_log hT_pos, one_div]
    exact (mul_le_mul_of_nonneg_right (h1.trans_eq h2) hd₀).trans_eq (by ring)
  set L8 : ℝ := Real.log (8 * (cardS : ℝ) * (cardA : ℝ) * (T : ℝ) / δ)
  set L4 : ℝ := Real.log (4 * (cardS : ℝ) * (cardA : ℝ) * (T : ℝ) / δ)
  have hS_ge : (1 : ℝ) ≤ (cardS : ℝ) := by exact_mod_cast hS
  have hA_ge : (1 : ℝ) ≤ (cardA : ℝ) := by exact_mod_cast hA
  have hSAT_ge : (1 : ℝ) ≤ (cardS : ℝ) * (cardA : ℝ) * (T : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hS_ge hA_ge) (by linarith)
  have h4_pos : 0 < 4 * (cardS : ℝ) * (cardA : ℝ) * (T : ℝ) / δ := by positivity
  have hL4_nn : 0 ≤ L4 := by
    dsimp only [L4]; refine Real.log_nonneg ?_; rw [one_le_div hδ₀]; linarith
  have hL4_le_L8 : L4 ≤ L8 := by
    dsimp only [L4, L8]
    exact Real.log_le_log h4_pos (div_le_div_of_nonneg_right (by linarith) hδ₀.le)
  have hL8_nn : 0 ≤ L8 := hL4_nn.trans hL4_le_L8
  have hsqrt_logT : Real.sqrt (Real.log (T : ℝ)) ≤ Real.log (T : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
  have h52 : (1 - γ) ^ ((5 : ℝ) / 2) = (1 - γ) ^ 2 * Real.sqrt (1 - γ) := by
    rw [show ((5 : ℝ) / 2) = (2 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add h1γ,
      Real.rpow_two, ← Real.sqrt_eq_rpow]
  have h52_pos : 0 < (1 - γ) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos h1γ _
  have hW1 : ((6 * C * rBar * γ / (1 - γ)) * Real.sqrt (2 * α * L4)) / (1 - γ) ≤
      9 * C * (rBar / (1 - γ) ^ ((5 : ℝ) / 2)) *
        (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) * Real.sqrt L8 := by
    have hsq_rew : Real.sqrt (2 * α * L4) =
        Real.sqrt 2 * Real.sqrt (Real.log (T : ℝ)) * Real.sqrt L4 /
          (Real.sqrt (1 - γ) * Real.sqrt (T : ℝ)) := by
      have harg : 2 * α * L4 = (2 * Real.log (T : ℝ) * L4) / ((1 - γ) * (T : ℝ)) := by
        dsimp only [α]; ring
      rw [harg, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by norm_num), Real.sqrt_mul h1γ.le]
    have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 :=
      (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num))
    rw [hsq_rew, h52]
    have hlhs_eq : ((6 * C * rBar * γ / (1 - γ)) *
          (Real.sqrt 2 * Real.sqrt (Real.log (T : ℝ)) * Real.sqrt L4 /
            (Real.sqrt (1 - γ) * Real.sqrt (T : ℝ)))) / (1 - γ) =
        (6 * Real.sqrt 2 * γ) * (C * (rBar / ((1 - γ) ^ 2 * Real.sqrt (1 - γ))) *
          (Real.sqrt (Real.log (T : ℝ)) / Real.sqrt (T : ℝ)) * Real.sqrt L4) := by
      field_simp [h1γ.ne', (Real.sqrt_pos.mpr h1γ).ne', (Real.sqrt_pos.mpr hT_pos).ne']
    rw [hlhs_eq]
    have hcoeff : 6 * Real.sqrt 2 * γ ≤ 9 := by nlinarith [Real.sqrt_nonneg 2]
    have hfact_nn : 0 ≤ C * (rBar / ((1 - γ) ^ 2 * Real.sqrt (1 - γ))) *
        (Real.sqrt (Real.log (T : ℝ)) / Real.sqrt (T : ℝ)) * Real.sqrt L4 := by positivity
    calc (6 * Real.sqrt 2 * γ) * (C * (rBar / ((1 - γ) ^ 2 * Real.sqrt (1 - γ))) *
            (Real.sqrt (Real.log (T : ℝ)) / Real.sqrt (T : ℝ)) * Real.sqrt L4)
        ≤ 9 * (C * (rBar / ((1 - γ) ^ 2 * Real.sqrt (1 - γ))) *
            (Real.sqrt (Real.log (T : ℝ)) / Real.sqrt (T : ℝ)) * Real.sqrt L4) :=
          mul_le_mul_of_nonneg_right hcoeff hfact_nn
      _ ≤ 9 * (C * (rBar / ((1 - γ) ^ 2 * Real.sqrt (1 - γ))) *
            (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) * Real.sqrt L8) := by gcongr
      _ = 9 * C * (rBar / ((1 - γ) ^ 2 * Real.sqrt (1 - γ))) *
            (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) * Real.sqrt L8 := by ring
  have hW2 : (K * α * C * rBar * Real.sqrt ((T : ℝ) * L8)) / (1 - γ) ≤
      K * C * (rBar / (1 - γ) ^ ((5 : ℝ) / 2)) *
        (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) * Real.sqrt L8 := by
    have hsqrt1γ : Real.sqrt (1 - γ) ≤ 1 := (Real.sqrt_le_sqrt h1γ_le).trans_eq Real.sqrt_one
    have hlhs_eq : (K * α * C * rBar * Real.sqrt ((T : ℝ) * L8)) / (1 - γ) =
        K * C * (rBar / (1 - γ) ^ 2) *
          (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) * Real.sqrt L8 := by
      dsimp only [α]; rw [Real.sqrt_mul hT_pos.le]
      have hdiv_T : Real.sqrt (T : ℝ) / (T : ℝ) = 1 / Real.sqrt (T : ℝ) := by
        rw [div_eq_div_iff hT_pos.ne' (Real.sqrt_pos.mpr hT_pos).ne', one_mul,
          Real.mul_self_sqrt hT_pos.le]
      calc (K * (Real.log (T : ℝ) / ((1 - γ) * (T : ℝ))) * C * rBar *
            (Real.sqrt (T : ℝ) * Real.sqrt L8)) / (1 - γ)
          = K * C * (rBar / (1 - γ) ^ 2) *
              (Real.log (T : ℝ) * (Real.sqrt (T : ℝ) / (T : ℝ))) * Real.sqrt L8 := by
            field_simp [h1γ.ne', hT_pos.ne']
        _ = K * C * (rBar / (1 - γ) ^ 2) *
              (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) * Real.sqrt L8 := by rw [hdiv_T]; ring
    rw [hlhs_eq, h52]
    have hinv_le : rBar / (1 - γ) ^ 2 ≤ rBar / ((1 - γ) ^ 2 * Real.sqrt (1 - γ)) :=
      div_le_div_of_nonneg_left hr (by positivity) (by nlinarith [Real.sqrt_pos.mpr h1γ])
    gcongr
  have hW_div : W / (1 - γ) =
      ((6 * C * rBar * γ / (1 - γ)) * Real.sqrt (2 * α * L4)) / (1 - γ) +
      (K * α * C * rBar * Real.sqrt ((T : ℝ) * L8)) / (1 - γ) +
      C * (rBar * Real.sqrt ε / (1 - γ)) := by dsimp only [W, L4, L8]; ring
  linarith

/-- **Section 6 Main Result** (`\label{sec:unboundedrewards}` of `arXiv:2409.03237v1`):
finite-time $\ell_\infty$ convergence of $\varepsilon$-robust synchronous Q-learning under
unbounded-support rewards with bounded mean $|R(s,a)| \le B$ ($B \ge 1$) and finite variance
$\mathrm{Var}(r(s,a)) \le \sigma^2$, setting $\bar{r} = \max(B, \sigma)$. -/
theorem theorem_main_result_unbounded {S A Ω : Type*}
    [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] [DecidableEq S]
    [Fintype A] [Nonempty A] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (P : S → A → PMF S) (R : S → A → ℝ) {γ δ ε B σ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 16) (hB : 1 ≤ B) (hσ : 0 ≤ σ)
    (hR : ∀ s a, |R s a| ≤ B) {T : ℕ} (hT : 3 ≤ T)
    (hstep_lt : Real.log (T : ℝ) / ((1 - γ) * (T : ℝ)) < 1)
    {sNext : ℕ → Ω → S → A → S} {rClean yObs : ℕ → Ω → S → A → ℝ}
    (hs_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ sNext t ω s a))
    (hy_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ yObs t ω s a))
    (hs_law : ∀ t s a s',
      μ[fun ω ↦ if sNext t ω s a = s' then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
        fun _ ↦ (P s a s').toReal)
    (hr_indep : ∀ s a, iIndepFun (fun k ω ↦ rClean k ω s a) μ)
    (hr_ident : ∀ k s a, IdentDistrib (fun ω ↦ rClean k ω s a) (fun ω ↦ rClean 0 ω s a) μ μ)
    (hr_mem : ∀ s a, MemLp (fun ω ↦ rClean 0 ω s a) 2 μ)
    (hr_mean : ∀ s a, ∫ ω, rClean 0 ω s a ∂μ = R s a)
    (hr_var : ∀ s a, variance (fun ω ↦ rClean 0 ω s a) μ ≤ σ ^ 2)
    (hcont : ∀ ω, IsStrongContamination ε
      (fun k s a ↦ rClean k ω s a) (fun k s a ↦ yObs k ω s a)) :
    let rBar := max B σ
    let α := Real.log (T : ℝ) / ((1 - γ) * (T : ℝ))
    let δ₁ := deltaOne δ (Fintype.card S) (Fintype.card A) T
    let Q := fun k ω ↦ robustQIter γ α trimMeanConst rBar ε δ₁ (sNext · ω) (yObs · ω) 0 k
    let d₀ := ‖(0 : S × A → ℝ) - optQValue P R hγ₀.le hγ₁‖
    let rhs := d₀ / (T : ℝ) +
      (9 + advBurnConst ε) * trimMeanConst * (rBar / (1 - γ) ^ ((5 : ℝ) / 2)) *
        (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) *
        Real.sqrt (Real.log (8 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / δ)) +
      trimMeanConst * (rBar * Real.sqrt ε / (1 - γ))
    μ.real {ω | rhs < ‖Q T ω - optQValue P R hγ₀.le hγ₁‖} ≤ δ := by
  intro rBar α δ₁ Q d₀ rhs
  have hr_ge1 : 1 ≤ rBar := hB.trans (le_max_left B σ)
  have hr : 0 ≤ rBar := by linarith
  have hR_rBar : ∀ s a, |R s a| ≤ rBar := fun s a ↦ (hR s a).trans (le_max_left B σ)
  have hr_var_rBar : ∀ s a, variance (fun ω ↦ rClean 0 ω s a) μ ≤ rBar ^ 2 := fun s a ↦
    (hr_var s a).trans (pow_le_pow_left₀ hσ (le_max_right B σ) 2)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hT_ge3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hlogT_gt1 : 1 < Real.log (T : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hT_pos]; exact Real.exp_one_lt_three.trans_le hT_ge3
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  set W₁ : ℝ := (6 * trimMeanConst * rBar * γ / (1 - γ)) *
    Real.sqrt (2 * α * Real.log (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / δ))
  set W₂ : ℝ := advBurnConst ε * α * trimMeanConst * rBar *
    Real.sqrt ((T : ℝ) * Real.log (8 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / δ)) +
    trimMeanConst * rBar * Real.sqrt ε
  let B₁ : Set Ω := {ω | ∃ t ∈ Finset.Icc 0 T,
    W₁ < noiseTermA1 α (fun k ↦ noiseErrVec P γ (sNext k ω) (Q k ω)) t}
  let B₂ : Set Ω := {ω | ∃ t ∈ Finset.Icc 0 T,
    W₂ < advTermA2 α (fun k ↦ rewardErrVec R
      (fun s a ↦ robustRewardEst trimMeanConst rBar ε δ₁ (fun j ↦ yObs j ω s a) k)) t}
  have hsub : {ω | rhs < ‖Q T ω - optQValue P R hγ₀.le hγ₁‖} ⊆ B₁ ∪ B₂ := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω; by_contra hnot
    rw [Set.mem_union, not_or] at hnot; refine not_lt.mpr ?_ hω
    have hWA : ∀ t ∈ Finset.Icc 0 T,
        noiseTermA1 α (fun k ↦ noiseErrVec P γ (sNext k ω) (Q k ω)) t +
          advTermA2 α (fun k ↦ rewardErrVec R
            (fun s a ↦ robustRewardEst trimMeanConst rBar ε δ₁ (fun j ↦ yObs j ω s a) k)) t ≤
          W₁ + W₂ := fun t ht ↦ add_le_add
      (not_lt.mp fun hlt ↦ hnot.1 ⟨t, ht, hlt⟩) (not_lt.mp fun hlt ↦ hnot.2 ⟨t, ht, hlt⟩)
    have hC0 : 0 ≤ trimMeanConst := by linarith [one_le_trimMeanConst]
    have hK0 : 0 ≤ advBurnConst ε := by dsimp only [advBurnConst]; positivity
    have hW_nn : 0 ≤ W₁ + W₂ := by dsimp only [W₁, W₂]; positivity
    have hind := ind_bound_of_noise_adv P R hγ₀.le hγ₁ hα_pos hstep_lt.le
      hW_nn (sNext · ω)
      (fun k s a ↦ robustRewardEst trimMeanConst rBar ε δ₁ (fun j ↦ yObs j ω s a) k)
      (Q · ω) (fun _ ↦ rfl) hWA T le_rfl
    have hrate := rate_bound_of_stepSize hγ₀.le hγ₁ hr hδ₀ hδ₁ hε₀
      (norm_nonneg ((0 : S × A → ℝ) - optQValue P R hγ₀.le hγ₁)) hK0 hC0
      (Fintype.card_pos (α := S)) (Fintype.card_pos (α := A)) hT hstep_lt
    have hW_eq : W₁ + W₂ =
        (6 * trimMeanConst * rBar * γ / (1 - γ)) *
          Real.sqrt (2 * α *
            Real.log (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / δ)) +
        advBurnConst ε * α * trimMeanConst * rBar *
          Real.sqrt ((T : ℝ) *
            Real.log (8 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / δ)) +
        trimMeanConst * rBar * Real.sqrt ε := by dsimp only [W₁, W₂]; ring
    rw [hW_eq] at hind; exact hind.trans hrate
  have hB1 := lemma_noise_Icc_zero ℱ P hγ₀ hγ₁ hα_pos hstep_lt one_le_trimMeanConst hr hδ₀ hδ₁
    hε₀ (by linarith) (by omega : 1 ≤ T) hs_meas hy_meas hs_law
  have hB2 := lemma_adversarialbnd_Icc_zero R hα_pos hstep_lt.le hε₀ hε₁
    hδ₀ hδ₁ hr hR_rBar (by omega : 1 ≤ T) hr_indep hr_ident hr_mem hr_mean hr_var_rBar hcont
  calc μ.real {ω | rhs < ‖Q T ω - optQValue P R hγ₀.le hγ₁‖}
      ≤ μ.real (B₁ ∪ B₂) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ μ.real B₁ + μ.real B₂ := measureReal_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hB1 hB2
    _ = δ := add_halves δ

/-- **Theorem 4** (`\label{theorem:theoremmainresult}` of `arXiv:2409.03237v1`):
finite-time $\ell_\infty$ convergence of $\varepsilon$-robust synchronous Q-learning under
bounded rewards $|r_t(s, a)| \le \bar{r}$ ($\bar{r} \ge 1$) and strong contamination
$\varepsilon < 1/16$, obtained by specializing `theorem_main_result_unbounded` with
$B = \sigma = \bar{r}$. -/
theorem theorem_main_result_bounded {S A Ω : Type*}
    [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] [DecidableEq S]
    [Fintype A] [Nonempty A] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (P : S → A → PMF S) (R : S → A → ℝ) {γ δ ε rBar : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 16) (hr : 1 ≤ rBar) {T : ℕ} (hT : 3 ≤ T)
    (hstep_lt : Real.log (T : ℝ) / ((1 - γ) * (T : ℝ)) < 1)
    {sNext : ℕ → Ω → S → A → S} {rClean yObs : ℕ → Ω → S → A → ℝ}
    (hs_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ sNext t ω s a))
    (hy_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ yObs t ω s a))
    (hs_law : ∀ t s a s',
      μ[fun ω ↦ if sNext t ω s a = s' then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
        fun _ ↦ (P s a s').toReal)
    (hr_meas : ∀ s a, Measurable (fun ω ↦ rClean 0 ω s a))
    (hr_indep : ∀ s a, iIndepFun (fun k ω ↦ rClean k ω s a) μ)
    (hr_ident : ∀ k s a, IdentDistrib (fun ω ↦ rClean k ω s a) (fun ω ↦ rClean 0 ω s a) μ μ)
    (hr_bound : ∀ k ω s a, |rClean k ω s a| ≤ rBar)
    (hr_mean : ∀ s a, ∫ ω, rClean 0 ω s a ∂μ = R s a)
    (hcont : ∀ ω, IsStrongContamination ε
      (fun k s a ↦ rClean k ω s a) (fun k s a ↦ yObs k ω s a)) :
    let α := Real.log (T : ℝ) / ((1 - γ) * (T : ℝ))
    let δ₁ := deltaOne δ (Fintype.card S) (Fintype.card A) T
    let Q := fun k ω ↦ robustQIter γ α trimMeanConst rBar ε δ₁ (sNext · ω) (yObs · ω) 0 k
    let d₀ := ‖(0 : S × A → ℝ) - optQValue P R hγ₀.le hγ₁‖
    let rhs := d₀ / (T : ℝ) +
      (9 + advBurnConst ε) * trimMeanConst * (rBar / (1 - γ) ^ ((5 : ℝ) / 2)) *
        (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) *
        Real.sqrt (Real.log (8 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / δ)) +
      trimMeanConst * (rBar * Real.sqrt ε / (1 - γ))
    μ.real {ω | rhs < ‖Q T ω - optQValue P R hγ₀.le hγ₁‖} ≤ δ := by
  have hr₀ : 0 ≤ rBar := by linarith
  have hr_mem : ∀ s a, MemLp (fun ω ↦ rClean 0 ω s a) 2 μ := fun s a ↦
    MemLp.of_bound (hr_meas s a).aestronglyMeasurable rBar
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hr_bound 0 ω s a)
  have hR : ∀ s a, |R s a| ≤ rBar := fun s a ↦ by
    rw [← hr_mean s a]
    exact abs_integral_le_integral_abs.trans
      ((integral_mono ((hr_mem s a).integrable one_le_two).norm
        (integrable_const rBar) (fun ω ↦ hr_bound 0 ω s a)).trans_eq (by simp))
  have hr_var : ∀ s a, variance (fun ω ↦ rClean 0 ω s a) μ ≤ rBar ^ 2 := fun s a ↦
    (variance_le_expectation_sq (hr_mem s a).aestronglyMeasurable).trans
      ((integral_mono (by simpa using (hr_mem s a).integrable_sq) (integrable_const (rBar ^ 2))
        (fun ω ↦ sq_le_sq.mpr (by simpa [abs_of_nonneg hr₀] using hr_bound 0 ω s a))).trans_eq
        (by simp))
  simpa only [max_self rBar] using
    theorem_main_result_unbounded ℱ P R hγ₀ hγ₁ hδ₀ hδ₁ hε₀ hε₁ hr hr₀ hR hT hstep_lt
      hs_meas hy_meas hs_law hr_indep hr_ident hr_mem hr_mean hr_var hcont

end MainTheorem

/-! ### Case-I Burn-In Counterexample (`Eq. (19)`, `\label{eqn:Errbnd}`) -/

section ErrataCounterexample

/-- Counterexample to Eq. `(19)` (`\label{eqn:Errbnd}` of `arXiv:2409.03237v1`, Case I of Lemma 5):
on a 1-state, 1-action MDP (`Unit`, `Unit`) with $\bar{r} = 1$, $\varepsilon = 0$, $\delta = 1 / 2$,
$\delta_1 = 1 / 4$, $T = T_{\lim}(\delta_1) \ge 1$, $\alpha = 1 / (2 (T + 1)^2) \in (0, 1)$,
$R(\cdot, \cdot) = -1$ (so $|R(s, a)| \le \bar{r}$), and $\tilde{r}_k(\cdot, \cdot) = 2 = G_k$ for
all $0 \le k \le T$ (so $|\tilde{r}_k(s, a)| \le G_k$), the cumulative discounted error norm at
$t = T_{\lim}(\delta_1)$ strictly exceeds $3 \alpha \bar{r} T_{\lim}(\delta_1)$ because the sum
$\sum_{k=0}^{T_{\lim}} \alpha (1 - \alpha)^{T_{\lim} - k} \mathcal{E}_k$ contains $T_{\lim} + 1$
positive terms. -/
theorem errata_eqn_errbnd_counterexample :
    let rBar : ℝ := 1
    let ε : ℝ := 0
    let δ : ℝ := 1 / 2
    let δ₁ : ℝ := 1 / 4
    let T : ℕ := tLim δ₁
    let α : ℝ := 1 / (2 * ((T : ℝ) + 1) ^ 2)
    let R : Unit → Unit → ℝ := fun _ _ ↦ -1
    let rEst : ℕ → Unit → Unit → ℝ := fun _ _ _ ↦ 2
    1 ≤ T ∧ 0 < α ∧ α < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < δ₁ ∧ δ₁ < 1 ∧
      (∀ s a, |R s a| ≤ rBar) ∧
      (∀ k ≤ T, ∀ s a, |rEst k s a| ≤ rewardThreshold trimMeanConst rBar ε δ₁ k) ∧
      ∃ t ∈ Finset.Icc 1 T,
        3 * α * rBar * (tLim δ₁ : ℝ) <
          advTermA2 α (fun k ↦ rewardErrVec R (rEst k)) t := by
  intro rBar ε δ δ₁ T α R rEst
  have h16 : (16 : ℝ) = 4 / δ₁ := by dsimp only [δ₁]; norm_num
  have hlog_gt2 : 2 < Real.log (4 / δ₁) := by
    rw [← h16, Real.lt_log_iff_exp_lt (by norm_num)]
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show Real.exp 2 < 16 by rw [h2]; nlinarith [Real.exp_pos 1]]
  have hT_ge1 : 1 ≤ T := by
    dsimp only [T]; rw [tLim_def, Nat.one_le_iff_ne_zero]
    exact ne_of_gt (Nat.ceil_pos.mpr (by linarith))
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_ge1
  have hTp1_pos : (0 : ℝ) < (T : ℝ) + 1 := by linarith
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_lt1 : α < 1 := by
    dsimp only [α]; rw [div_lt_one (by positivity)]; nlinarith
  have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα_lt1.le
  have hbern : ∀ m : ℕ, 1 - (m : ℝ) * α ≤ (1 - α) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ']
      have hsq : 0 ≤ (m : ℝ) * α ^ 2 := by positivity
      have hmul : (1 - (m : ℝ) * α) * (1 - α) ≤ (1 - α) ^ m * (1 - α) :=
        mul_le_mul_of_nonneg_right ih h1α_nn
      have hlin : 1 - ((m + 1 : ℕ) : ℝ) * α ≤ (1 - (m : ℝ) * α) * (1 - α) := by
        push_cast; nlinarith
      exact (hlin.trans hmul).trans_eq (mul_comm _ _)
  refine ⟨hT_ge1, hα_pos, hα_lt1, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ _ ↦ by dsimp only [R, rBar]; norm_num,
    fun k hk _ _ ↦ ?_,
    T, Finset.mem_Icc.mpr ⟨hT_ge1, le_rfl⟩, ?_⟩
  · dsimp only [rEst, rBar, T] at hk ⊢
    rw [rewardThreshold_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot]
    norm_num
  · have hsum_ge : ((T : ℝ) + 1) * (1 - (T : ℝ) * α) ≤
        ∑ k ∈ Finset.range (T + 1), (1 - α) ^ (T - k) := by
      have hterm : ∀ k ∈ Finset.range (T + 1), 1 - (T : ℝ) * α ≤ (1 - α) ^ (T - k) := by
        intro k hk
        have hkT : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h1 : 1 - (T : ℝ) * α ≤ 1 - ((T - k : ℕ) : ℝ) * α := by
          have hcast : ((T - k : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T k
          nlinarith
        exact h1.trans (hbern (T - k))
      calc ((T : ℝ) + 1) * (1 - (T : ℝ) * α)
          = ∑ _k ∈ Finset.range (T + 1), (1 - (T : ℝ) * α) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ k ∈ Finset.range (T + 1), (1 - α) ^ (T - k) :=
            Finset.sum_le_sum hterm
    have hnorm_ge : 3 * α * ((T : ℝ) + 1) * (1 - (T : ℝ) * α) ≤
        advTermA2 α (fun k ↦ rewardErrVec R (rEst k)) T := by
      rw [advTermA2_def]
      have hpt : |∑ k ∈ Finset.range (T + 1),
            α * (1 - α) ^ (T - k) * rewardErrVec R (rEst k) ((), ())| ≤
          ‖∑ k ∈ Finset.range (T + 1),
            (α * (1 - α) ^ (T - k)) • rewardErrVec R (rEst k)‖ := by
        simpa using norm_le_pi_norm
          (∑ k ∈ Finset.range (T + 1), (α * (1 - α) ^ (T - k)) • rewardErrVec R (rEst k))
          ((), ())
      have herr : ∀ k, rewardErrVec R (rEst k) ((), ()) = 3 := fun _ ↦ by
        dsimp only [R, rEst]; norm_num
      have heq : ∑ k ∈ Finset.range (T + 1),
            α * (1 - α) ^ (T - k) * rewardErrVec R (rEst k) ((), ()) =
          3 * α * ∑ k ∈ Finset.range (T + 1), (1 - α) ^ (T - k) := by
        calc ∑ k ∈ Finset.range (T + 1),
              α * (1 - α) ^ (T - k) * rewardErrVec R (rEst k) ((), ())
            = ∑ k ∈ Finset.range (T + 1), (3 * α) * (1 - α) ^ (T - k) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [herr k]; ring
          _ = 3 * α * ∑ k ∈ Finset.range (T + 1), (1 - α) ^ (T - k) := by
              rw [Finset.mul_sum]
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (T + 1), (1 - α) ^ (T - k) :=
        Finset.sum_nonneg fun _ _ ↦ pow_nonneg h1α_nn _
      calc 3 * α * ((T : ℝ) + 1) * (1 - (T : ℝ) * α)
          = 3 * α * (((T : ℝ) + 1) * (1 - (T : ℝ) * α)) := by ring
        _ ≤ 3 * α * ∑ k ∈ Finset.range (T + 1), (1 - α) ^ (T - k) := by gcongr
        _ ≤ |3 * α * ∑ k ∈ Finset.range (T + 1), (1 - α) ^ (T - k)| := le_abs_self _
        _ = |∑ k ∈ Finset.range (T + 1),
              α * (1 - α) ^ (T - k) * rewardErrVec R (rEst k) ((), ())| := by rw [heq]
        _ ≤ ‖∑ k ∈ Finset.range (T + 1),
              (α * (1 - α) ^ (T - k)) • rewardErrVec R (rEst k)‖ := hpt
    have hstrict : (T : ℝ) < ((T : ℝ) + 1) * (1 - (T : ℝ) * α) := by
      have hα_mul : ((T : ℝ) + 1) * α = 1 / (2 * ((T : ℝ) + 1)) := by
        dsimp only [α]; field_simp [hTp1_pos.ne']
      have hlin : ((T : ℝ) + 1) * (1 - (T : ℝ) * α) =
          ((T : ℝ) + 1) - (T : ℝ) * (((T : ℝ) + 1) * α) := by ring
      rw [hlin, hα_mul]
      have hfrac_lt : (T : ℝ) * (1 / (2 * ((T : ℝ) + 1))) < 1 := by
        rw [mul_one_div, div_lt_one (by linarith)]; linarith
      linarith
    have hrhs_eq : 3 * α * rBar * (tLim δ₁ : ℝ) = 3 * α * (T : ℝ) := by
      dsimp only [rBar, T]; ring
    rw [hrhs_eq]
    calc 3 * α * (T : ℝ)
        < 3 * α * (((T : ℝ) + 1) * (1 - (T : ℝ) * α)) := by gcongr
      _ = 3 * α * ((T : ℝ) + 1) * (1 - (T : ℝ) * α) := by ring
      _ ≤ advTermA2 α (fun k ↦ rewardErrVec R (rEst k)) T := hnorm_ge

end ErrataCounterexample

end Papers.arxiv_2409_03237
