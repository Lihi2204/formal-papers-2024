module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Eslava, Sergio I. López, Marco L.
   Ortiz, "A degree-biased cutting process for random recursive trees", arXiv:2408.05168,
   https://arxiv.org/abs/2408.05168. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import PaperLib.Probability.RandomWalk.BarrierWalk.Renewal
public import Papers.arxiv_2408_05168.Defs
public import Papers.arxiv_2408_05168.RecursiveDistribution
public import Papers.arxiv_2408_05168.SplittingAndSize

import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Probability.ConditionalProbability

/-!
# Stochastic Domination of Deletion Times by Harmonic Barrier Jumps

Proof of Theorem 1.5 (`\label{thm: domination}`) from Laura Eslava, Sergio I. López, and
Marco L. Ortiz, *A degree-biased cutting process for random recursive trees*, `arXiv:2408.05168v2`
(`arXiv:2408.05168`), Sections 1.2 and 3.1 (`Arxive2.tex:256-262`, `461-498`):

1. Almost-sure step and jump bounds for $J_n = \mathrm{harmonicBarrierJumps}\ n$, exact small-$n$
   distributions ($J_0 = J_1 = 0$ a.s., $J_2 = J_3 = 1$ a.s., $1 \le J_n$ a.s. for $n \ge 2$), and
   positivity of $\mathbf{P}(\zeta \le n) \ge 1/6$ for $n \ge 2$.
2. First-step renewal equations for $J_n$ (`\eqref{eq: recursive}` and `\eqref{eq: middle}`) and the
   conditional jump-probability comparison `\eqref{eq: key}` against the cut-size law of
   $|T_n^{(v_1)}|$.
3. Tail-probability recursion `\eqref{eq: last}` for $K_n = \mathrm{deletionCuts}\ n$, inductive
   tail domination $\mathbf{P}(K_n \ge j) \le \mathbf{P}(J_n \ge j)$, `IsStochasticallyDominated`,
   `IsMonotoneCoupling`, small-$n$ equality ($1 \le n \le 3$), and strict domination at $n = 4$.

## Main declarations

- Small-$n$ & support properties of $J_n$: `ae_forall_two_le_harmonicWalkStep`,
  `ae_harmonicBarrierJumps_le`, `ae_harmonicBarrierJumps_of_le_one`,
  `measureReal_harmonicBarrierJumps_zero_eq_zero`, `measureReal_harmonicBarrierJumps_one_eq_zero`,
  `one_sixth_le_harmonicJumpMeasure_real_Iic`, `harmonicJumpMeasure_real_Iic_pos`,
  `measureReal_one_le_harmonicBarrierJumps`, `measureReal_harmonicBarrierJumps_two_eq_one`,
  `measureReal_harmonicBarrierJumps_three_eq_one`.
- Equations `\eqref{eq: recursive}`, `\eqref{eq: middle}`, `\eqref{eq: key}`, `\eqref{eq: last}`:
  `measureReal_harmonicBarrierJumps_eq_of_two_le`,
  `measureReal_le_harmonicBarrierJumps_of_two_le`, `inv_harmonicJumpMeasure_Iic_ge`,
  `cond_harmonicJump_ge_cutSize`, `measureReal_le_deletionCuts_of_two_le`.
- Theorem 1.5 & witnesses: `measureReal_le_deletionCuts_le_harmonicBarrierJumps`,
  `isStochasticallyDominated_deletionCuts_harmonicBarrierJumps`,
  `exists_isMonotoneCoupling_deletionCuts_harmonicBarrierJumps`,
  `map_deletionCuts_eq_map_harmonicBarrierJumps_of_le_three`,
  `measureReal_deletionCuts_four_two`, `measureReal_harmonicBarrierJumps_four_two`,
  `strict_domination_witness_four`.

## Source correspondence

- `\label{eq: recursive}`, `\label{eq: key}`, `\label{eq: middle}`, `\label{eq: last}` in
  `Arxive2.tex`: `measureReal_harmonicBarrierJumps_eq_of_two_le`,
  `cond_harmonicJump_ge_cutSize`, `measureReal_le_harmonicBarrierJumps_of_two_le`,
  `measureReal_le_deletionCuts_of_two_le`.
- Theorem 1.5 (`\label{thm: domination}`) in `Arxive2.tex`:
  `measureReal_le_deletionCuts_le_harmonicBarrierJumps`,
  `isStochasticallyDominated_deletionCuts_harmonicBarrierJumps`,
  `exists_isMonotoneCoupling_deletionCuts_harmonicBarrierJumps`.
-/

public section

namespace Papers.arxiv_2408_05168

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Nat

/-! ### 1. Almost-Sure Bounds and Small-`n` Distributions for $J_n$ -/

/-- Almost surely under `harmonicWalkMeasure`, every step `harmonicWalkStep i` is at least `2`. -/
theorem ae_forall_two_le_harmonicWalkStep :
    ∀ᵐ ω ∂harmonicWalkMeasure, ∀ i : ℕ, 2 ≤ harmonicWalkStep i ω :=
  ae_all_iff.mpr fun i ↦
    (identDistrib_harmonicWalkStep i).symm.ae_snd MeasurableSet.of_discrete
      ae_two_le_harmonicWalkStep_zero

/-- Almost surely under `harmonicWalkMeasure`, `harmonicBarrierJumps n ω ≤ n`. -/
theorem ae_harmonicBarrierJumps_le (n : ℕ) :
    ∀ᵐ ω ∂harmonicWalkMeasure, harmonicBarrierJumps n ω ≤ n := by
  have h1 := ae_forall_one_le identDistrib_harmonicWalkStep ae_one_le_harmonicWalkStep_zero
  filter_upwards [h1] with ω hω
  rw [harmonicBarrierJumps_def]
  exact Nat.lt_succ_iff.mp (barrierJumpCount_lt hω (Nat.succ_pos n))

private lemma ae_barrierJumpCount_eq_zero_of_le_one {m : ℕ} (hm : m ≤ 1) :
    ∀ᵐ ω ∂harmonicWalkMeasure, barrierJumpCount harmonicWalkStep (m + 1) ω = 0 := by
  filter_upwards [ae_forall_two_le_harmonicWalkStep] with ω hω
  exact barrierJumpCount_eq_zero_of_forall_le fun i ↦ by have := hω i; omega

/-- For `n ≤ 1`, `harmonicBarrierJumps n = 0` almost surely under `harmonicWalkMeasure`. -/
theorem ae_harmonicBarrierJumps_of_le_one {n : ℕ} (hn : n ≤ 1) :
    ∀ᵐ ω ∂harmonicWalkMeasure, harmonicBarrierJumps n ω = 0 := by
  filter_upwards [ae_barrierJumpCount_eq_zero_of_le_one hn] with ω hω
  rwa [harmonicBarrierJumps_def]

private lemma measureReal_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : ∀ᵐ ω ∂μ, ω ∈ s) : μ.real s = 1 := by
  rw [measureReal_congr (show s =ᵐ[μ] Set.univ from
    hs.mono fun _ h ↦ ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ h⟩), probReal_univ]

private lemma ae_of_measureReal_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) (h1 : μ.real s = 1) :
    ∀ᵐ ω ∂μ, ω ∈ s := by
  rw [ae_iff]; change μ sᶜ = 0
  rw [← measureReal_eq_zero_iff, probReal_compl_eq_one_sub hs, h1, sub_self]

/-- Under `harmonicWalkMeasure`, $J_0 = 0$ almost surely. -/
theorem measureReal_harmonicBarrierJumps_zero_eq_zero :
    harmonicWalkMeasure.real {ω : HarmonicWalkSpace | harmonicBarrierJumps 0 ω = 0} = 1 :=
  measureReal_eq_one_of_ae (ae_harmonicBarrierJumps_of_le_one (by decide))

/-- Under `harmonicWalkMeasure`, $J_1 = 0$ almost surely. -/
theorem measureReal_harmonicBarrierJumps_one_eq_zero :
    harmonicWalkMeasure.real {ω : HarmonicWalkSpace | harmonicBarrierJumps 1 ω = 0} = 1 :=
  measureReal_eq_one_of_ae (ae_harmonicBarrierJumps_of_le_one (by decide))

private lemma harmonicWalkMeasure_step_lt_succ (n : ℕ) :
    harmonicWalkMeasure.real {ω : HarmonicWalkSpace | harmonicWalkStep 0 ω < n + 1} =
      harmonicJumpMeasure.real (Set.Iic n) := by
  rw [show {ω : HarmonicWalkSpace | harmonicWalkStep 0 ω < n + 1} =
      harmonicWalkStep 0 ⁻¹' Set.Iic n by ext; simp,
    ← map_measureReal_apply (measurable_harmonicWalkStep 0) MeasurableSet.of_discrete,
    map_harmonicWalkStep 0]

private lemma harmonicWalkMeasure_step_eq (k : ℕ) :
    harmonicWalkMeasure.real {ω : HarmonicWalkSpace | harmonicWalkStep 0 ω = k} =
      harmonicJumpMeasure.real {k} := by
  rw [show {ω : HarmonicWalkSpace | harmonicWalkStep 0 ω = k} =
      harmonicWalkStep 0 ⁻¹' {k} by ext; simp,
    ← map_measureReal_apply (measurable_harmonicWalkStep 0) MeasurableSet.of_discrete,
    map_harmonicWalkStep 0]

/-- For `2 ≤ n`, $\mathbf{P}(\zeta \le n) \ge 1/6$. -/
theorem one_sixth_le_harmonicJumpMeasure_real_Iic {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) / 6 ≤ harmonicJumpMeasure.real (Set.Iic n) := by
  rw [harmonicJumpMeasure_real_Iic hn, ← sum_harmonicJumpMass_Icc hn]
  have h2 : harmonicJumpMass 2 ≤ ∑ k ∈ Finset.Icc 2 n, harmonicJumpMass k :=
    Finset.single_le_sum (fun k _ ↦ harmonicJumpMass_nonneg k) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
  have hval : harmonicJumpMass 2 = (1 : ℝ) / 6 := by
    rw [harmonicJumpMass_of_two_le (by decide)]; norm_num [harmonic]
  linarith

/-- For `2 ≤ n`, $\mathbf{P}(\zeta \le n) > 0$. -/
theorem harmonicJumpMeasure_real_Iic_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < harmonicJumpMeasure.real (Set.Iic n) :=
  lt_of_lt_of_le (by norm_num) (one_sixth_le_harmonicJumpMeasure_real_Iic hn)

private lemma harmonicWalkMeasure_step_lt_succ_sum (n : ℕ) :
    (∑ k ∈ Finset.Ico 1 (n + 1),
      harmonicWalkMeasure.real {ω : HarmonicWalkSpace | harmonicWalkStep 0 ω = k}) =
      harmonicJumpMeasure.real (Set.Iic n) := by
  have hae_lt : {ω : HarmonicWalkSpace | harmonicWalkStep 0 ω < n + 1} =ᵐ[harmonicWalkMeasure]
      ⋃ k ∈ Finset.Ico 1 (n + 1), {ω : HarmonicWalkSpace | harmonicWalkStep 0 ω = k} := by
    filter_upwards [ae_one_le_harmonicWalkStep_zero] with ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Ico]
    exact ⟨fun hlt ↦ ⟨harmonicWalkStep 0 ω, ⟨hω, hlt⟩, rfl⟩, fun ⟨_, hk, heq⟩ ↦ by omega⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Ico 1 (n + 1) : Set ℕ)
      (fun k ↦ {ω : HarmonicWalkSpace | harmonicWalkStep 0 ω = k}) := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [← harmonicWalkMeasure_step_lt_succ n, measureReal_congr hae_lt,
    measureReal_biUnion_finset hdisj
      (fun k _ ↦ (measurable_harmonicWalkStep 0) (measurableSet_singleton k))]

/-- For `2 ≤ n`, $J_n \ge 1$ almost surely under `harmonicWalkMeasure`. -/
theorem measureReal_one_le_harmonicBarrierJumps {n : ℕ} (hn : 2 ≤ n) :
    harmonicWalkMeasure.real {ω : HarmonicWalkSpace | 1 ≤ harmonicBarrierJumps n ω} = 1 := by
  have hrec := ProbabilityTheory.measureReal_le_barrierJumpCount_eq_succ
    measurable_harmonicWalkStep iIndepFun_harmonicWalkStep identDistrib_harmonicWalkStep
    ae_one_le_harmonicWalkStep_zero (n := n + 1) (Nat.succ_pos n) 0
  simp only [Nat.zero_add] at hrec
  have hrhs_term : ∀ k ∈ Finset.Ico 1 (n + 1),
      harmonicWalkMeasure.real {ω | harmonicWalkStep 0 ω = k} *
        harmonicWalkMeasure.real {ω | 0 ≤ barrierJumpCount harmonicWalkStep (n + 1 - k) ω} =
        harmonicWalkMeasure.real {ω | harmonicWalkStep 0 ω = k} := fun k _ ↦ by
    rw [show {ω : HarmonicWalkSpace | 0 ≤ barrierJumpCount harmonicWalkStep (n + 1 - k) ω} =
        Set.univ by ext; simp, probReal_univ, mul_one]
  rw [Finset.sum_congr rfl hrhs_term, harmonicWalkMeasure_step_lt_succ_sum,
    harmonicWalkMeasure_step_lt_succ] at hrec
  simp_rw [harmonicBarrierJumps_def]
  exact mul_left_cancel₀ (harmonicJumpMeasure_real_Iic_pos hn).ne'
    (hrec.trans (mul_one _).symm)

private lemma measureReal_harmonicBarrierJumps_eq_one_of_le_three {n : ℕ}
    (hn2 : 2 ≤ n) (hn3 : n ≤ 3) :
    harmonicWalkMeasure.real {ω : HarmonicWalkSpace | harmonicBarrierJumps n ω = 1} = 1 := by
  have hrec := ProbabilityTheory.measureReal_barrierJumpCount_eq_succ
    measurable_harmonicWalkStep iIndepFun_harmonicWalkStep identDistrib_harmonicWalkStep
    ae_one_le_harmonicWalkStep_zero (n + 1) 0
  simp only [Nat.zero_add] at hrec
  have hrhs_term : ∀ k ∈ Finset.Ico 1 (n + 1),
      harmonicWalkMeasure.real {ω | harmonicWalkStep 0 ω = k} *
        harmonicWalkMeasure.real {ω | barrierJumpCount harmonicWalkStep (n + 1 - k) ω = 0} =
        harmonicWalkMeasure.real {ω | harmonicWalkStep 0 ω = k} := fun k hk ↦ by
    rcases (Finset.mem_Ico.mp hk) with ⟨hk1, hkn⟩
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · rw [harmonicWalkMeasure_step_eq 1, harmonicJumpMeasure_real_singleton 1,
        harmonicJumpMass_one, zero_mul]
    · rw [show n + 1 - k = (n - k) + 1 by omega,
        measureReal_eq_one_of_ae (s := {ω | barrierJumpCount harmonicWalkStep (n - k + 1) ω = 0})
          (ae_barrierJumpCount_eq_zero_of_le_one (by omega)), mul_one]
  rw [Finset.sum_congr rfl hrhs_term, harmonicWalkMeasure_step_lt_succ_sum,
    harmonicWalkMeasure_step_lt_succ] at hrec
  simp_rw [harmonicBarrierJumps_def]
  exact mul_left_cancel₀ (harmonicJumpMeasure_real_Iic_pos hn2).ne'
    (hrec.trans (mul_one _).symm)

/-- Under `harmonicWalkMeasure`, $J_2 = 1$ almost surely. -/
theorem measureReal_harmonicBarrierJumps_two_eq_one :
    harmonicWalkMeasure.real {ω : HarmonicWalkSpace | harmonicBarrierJumps 2 ω = 1} = 1 :=
  measureReal_harmonicBarrierJumps_eq_one_of_le_three (by decide) (by decide)

/-- Under `harmonicWalkMeasure`, $J_3 = 1$ almost surely. -/
theorem measureReal_harmonicBarrierJumps_three_eq_one :
    harmonicWalkMeasure.real {ω : HarmonicWalkSpace | harmonicBarrierJumps 3 ω = 1} = 1 :=
  measureReal_harmonicBarrierJumps_eq_one_of_le_three (by decide) (by decide)

/-! ### 2. Recursive Equations for $J_n$ and Conditional Step Comparison -/

private lemma barrier_sum_eq_cond_sum {n : ℕ} (hn : 4 ≤ n) (lhs : ℝ)
    (f : ℕ → ℝ) (hf_le : ∀ m ≤ 2, f m = 0)
    (hrec : harmonicJumpMeasure.real (Set.Iic n) * lhs =
      ∑ k ∈ Finset.Ico 1 (n + 1),
        harmonicWalkMeasure.real {ω : HarmonicWalkSpace | harmonicWalkStep 0 ω = k} *
          f (n + 1 - k)) :
    lhs = ∑ k ∈ Finset.Icc 2 (n - 2),
      (ProbabilityTheory.cond harmonicJumpMeasure (Set.Iic n)).real {k} *
        f ((n - k) + 1) := by
  have hsub : Finset.Icc 2 (n - 2) ⊆ Finset.Ico 1 (n + 1) := fun k hk ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨hk2, hkn⟩
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have htrim : (∑ k ∈ Finset.Ico 1 (n + 1),
      harmonicWalkMeasure.real {ω : HarmonicWalkSpace | harmonicWalkStep 0 ω = k} *
        f (n + 1 - k)) =
      ∑ k ∈ Finset.Icc 2 (n - 2),
        harmonicJumpMeasure.real {k} * f ((n - k) + 1) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rcases Finset.mem_Icc.mp hk with ⟨_, hkn⟩
      rw [harmonicWalkMeasure_step_eq k, show n + 1 - k = (n - k) + 1 by omega]
    · intro k hk hnot
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hkn⟩
      have hnot' : ¬ (2 ≤ k ∧ k ≤ n - 2) := fun h ↦ hnot (Finset.mem_Icc.mpr h)
      rcases (by omega : k = 1 ∨ n - 1 ≤ k) with rfl | hge
      · rw [harmonicWalkMeasure_step_eq 1, harmonicJumpMeasure_real_singleton 1,
          harmonicJumpMass_one, zero_mul]
      · rw [hf_le (n + 1 - k) (by omega), mul_zero]
  have hpos := harmonicJumpMeasure_real_Iic_pos (by omega : 2 ≤ n)
  rw [htrim] at hrec
  have hdiv : lhs = ∑ k ∈ Finset.Icc 2 (n - 2),
      (harmonicJumpMeasure.real {k} / harmonicJumpMeasure.real (Set.Iic n)) *
        f ((n - k) + 1) := by
    rw [eq_inv_mul_iff_mul_eq₀ hpos.ne' |>.mpr hrec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [div_eq_inv_mul]; ring
  rw [hdiv]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hksub : ({k} : Set ℕ) ⊆ Set.Iic n := Set.singleton_subset_iff.mpr
    (Set.mem_Iic.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
  rw [ProbabilityTheory.cond_real_of_subset MeasurableSet.of_discrete hksub]

private lemma measureReal_barrierJumpCount_le_two_null {m : ℕ} (hm : m ≤ 2) (p : ℕ → Prop)
    (hp : ¬ p 0) :
    harmonicWalkMeasure.real
      {ω : HarmonicWalkSpace | p (barrierJumpCount harmonicWalkStep m ω)} = 0 := by
  have hemp : {ω : HarmonicWalkSpace | p (barrierJumpCount harmonicWalkStep m ω)} =ᵐ[
      harmonicWalkMeasure] (∅ : Set HarmonicWalkSpace) := by
    filter_upwards [ae_forall_two_le_harmonicWalkStep] with ω hω
    have h0 := barrierJumpCount_eq_zero_of_forall_le (ξ := harmonicWalkStep) (n := m) (ω := ω)
      fun i ↦ by have := hω i; omega
    exact ⟨fun h ↦ hp (h0 ▸ h), False.elim⟩
  rw [measureReal_congr hemp, measureReal_empty]

/-- Recursive probability distribution for $J_n$ (`4 ≤ n`, `2 ≤ j`, `\eqref{eq: recursive}`):
$\mathbf{P}(J_n = j) = \sum_{k=2}^{n-2} \mathbf{P}(\zeta = k \mid \zeta \le n)\,
\mathbf{P}(J_{n-k} = j - 1)$. -/
theorem measureReal_harmonicBarrierJumps_eq_of_two_le {n j : ℕ} (hn : 4 ≤ n) (hj : 2 ≤ j) :
    harmonicWalkMeasure.real {ω : HarmonicWalkSpace | harmonicBarrierJumps n ω = j} =
      ∑ k ∈ Finset.Icc 2 (n - 2),
        (ProbabilityTheory.cond harmonicJumpMeasure (Set.Iic n)).real {k} *
          harmonicWalkMeasure.real
            {ω : HarmonicWalkSpace | harmonicBarrierJumps (n - k) ω = j - 1} := by
  have hrec := ProbabilityTheory.measureReal_barrierJumpCount_eq_succ
    measurable_harmonicWalkStep iIndepFun_harmonicWalkStep identDistrib_harmonicWalkStep
    ae_one_le_harmonicWalkStep_zero (n + 1) (j - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j), harmonicWalkMeasure_step_lt_succ] at hrec
  simp_rw [harmonicBarrierJumps_def]
  exact barrier_sum_eq_cond_sum hn _
    (fun m ↦ harmonicWalkMeasure.real
      {ω : HarmonicWalkSpace | barrierJumpCount harmonicWalkStep m ω = j - 1})
    (fun _ hm ↦ measureReal_barrierJumpCount_le_two_null hm (· = j - 1) (by omega)) hrec

/-- Recursive tail probability for $J_n$ (`4 ≤ n`, `2 ≤ j`, `\eqref{eq: middle}`):
$\mathbf{P}(J_n \ge j) = \sum_{k=2}^{n-2} \mathbf{P}(\zeta = k \mid \zeta \le n)\,
\mathbf{P}(J_{n-k} \ge j - 1)$. -/
theorem measureReal_le_harmonicBarrierJumps_of_two_le {n j : ℕ} (hn : 4 ≤ n) (hj : 2 ≤ j) :
    harmonicWalkMeasure.real {ω : HarmonicWalkSpace | j ≤ harmonicBarrierJumps n ω} =
      ∑ k ∈ Finset.Icc 2 (n - 2),
        (ProbabilityTheory.cond harmonicJumpMeasure (Set.Iic n)).real {k} *
          harmonicWalkMeasure.real
            {ω : HarmonicWalkSpace | j - 1 ≤ harmonicBarrierJumps (n - k) ω} := by
  have hrec := ProbabilityTheory.measureReal_le_barrierJumpCount_eq_succ
    measurable_harmonicWalkStep iIndepFun_harmonicWalkStep identDistrib_harmonicWalkStep
    ae_one_le_harmonicWalkStep_zero (n := n + 1) (Nat.succ_pos n) (j - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j), harmonicWalkMeasure_step_lt_succ] at hrec
  simp_rw [harmonicBarrierJumps_def]
  exact barrier_sum_eq_cond_sum hn _
    (fun m ↦ harmonicWalkMeasure.real
      {ω : HarmonicWalkSpace | j - 1 ≤ barrierJumpCount harmonicWalkStep m ω})
    (fun _ hm ↦ measureReal_barrierJumpCount_le_two_null hm (j - 1 ≤ ·) (by omega)) hrec

/-- Reciprocal lower bound (`2 ≤ n`, `Arxive2.tex:479`):
$\frac{n}{n - 1} \le \mathbf{P}(\zeta \le n)^{-1}$. -/
theorem inv_harmonicJumpMeasure_Iic_ge {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / ((n : ℝ) - 1) ≤ (harmonicJumpMeasure.real (Set.Iic n))⁻¹ := by
  have hpos : 0 < harmonicJumpMeasure.real (Set.Iic n) := harmonicJumpMeasure_real_Iic_pos hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hharm_nn : (0 : ℝ) ≤ (harmonic (n - 1) : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hle : harmonicJumpMeasure.real (Set.Iic n) ≤ ((n : ℝ) - 1) / (n : ℝ) := by
    rw [harmonicJumpMeasure_real_Iic hn]
    have hdiv_nn : 0 ≤ (harmonic (n - 1) : ℝ) / ((n : ℝ) + 1) := by positivity
    have h1 : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp
    linarith
  simpa only [inv_div] using inv_anti₀ hpos hle

/-- Key step-probability dominance `\eqref{eq: key}`: for `2 ≤ k` and `k < n`,
$\mathbf{P}(|T_n^{(v_1)}| = k) \le \mathbf{P}(\zeta = k \mid \zeta \le n)$. -/
theorem cond_harmonicJump_ge_cutSize {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    (oneCutMeasure n).real {ω : OneCutSpace n | oneCutSubtreeSize ω = k} ≤
      (ProbabilityTheory.cond harmonicJumpMeasure (Set.Iic n)).real {k} := by
  have hn : 2 ≤ n := by omega
  have hsub : ({k} : Set ℕ) ⊆ Set.Iic n := Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr hkn.le)
  rw [oneCutMeasure_cutSubtreeSize_eq hn k, ite_eq_left ⟨hk2, hkn⟩,
    ProbabilityTheory.cond_real_of_subset MeasurableSet.of_discrete hsub,
    harmonicJumpMeasure_real_singleton, harmonicJumpMass_of_two_le hk2]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hlhs : (n : ℝ) * (harmonic (k - 1) : ℝ) / (((n : ℝ) - 1) * ((k : ℝ) + 1) * (k : ℝ)) =
      ((harmonic (k - 1) : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) * ((n : ℝ) / ((n : ℝ) - 1)) := by
    field_simp
  rw [hlhs, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_harmonicJumpMeasure_Iic_ge hn)
    (by rw [← div_eq_mul_inv, ← harmonicJumpMass_of_two_le hk2]; exact harmonicJumpMass_nonneg k)

/-! ### 3. Tail Recursion for $K_n$ and Theorem 1.5 (Stochastic Domination) -/

/-- Recursive tail probability for $K_n$ (`4 ≤ n`, `2 ≤ j`, `\eqref{eq: last}`):
$\mathbf{P}(K_n \ge j) = \sum_{k=2}^{n-2} \mathbf{P}(|T_n^{(v_1)}| = k)\,
\mathbf{P}(K_{n-k} \ge j - 1)$. -/
theorem measureReal_le_deletionCuts_of_two_le {n j : ℕ} (hn : 4 ≤ n) (hj : 2 ≤ j) :
    (cutProcessMeasure n).real {ω : CutProcessSpace n | j ≤ deletionCuts n ω} =
      ∑ k ∈ Finset.Icc 2 (n - 2),
        (oneCutMeasure n).real {x : OneCutSpace n | oneCutSubtreeSize x = k} *
          (cutProcessMeasure (n - k)).real
            {ω' : CutProcessSpace (n - k) | j - 1 ≤ deletionCuts (n - k) ω'} := by
  let _instPn : IsProbabilityMeasure (cutProcessMeasure n) :=
    isProbabilityMeasure_cutProcessMeasure (by omega)
  have hpart_n : {ω : CutProcessSpace n | j ≤ deletionCuts n ω} =
      ⋃ i ∈ Finset.Icc j n, {ω : CutProcessSpace n | deletionCuts n ω = i} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
    exact ⟨fun hle ↦ ⟨deletionCuts n ω,
      ⟨hle, (deletionCuts_le_sub_one (by omega) ω).trans (Nat.sub_le n 1)⟩, rfl⟩,
      fun ⟨_, hi, heq⟩ ↦ heq ▸ hi.1⟩
  have hdisj_n : Set.PairwiseDisjoint (Finset.Icc j n : Set ℕ)
      (fun i ↦ {ω : CutProcessSpace n | deletionCuts n ω = i}) := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hpart_n, measureReal_biUnion_finset hdisj_n
    (fun i _ ↦ (measurable_deletionCuts n) (measurableSet_singleton i))]
  have hsum_eq : (∑ i ∈ Finset.Icc j n,
      (cutProcessMeasure n).real {ω : CutProcessSpace n | deletionCuts n ω = i}) =
      ∑ i ∈ Finset.Icc j n, ∑ k ∈ Finset.Icc 2 (n - 2),
        (oneCutMeasure n).real {x : OneCutSpace n | oneCutSubtreeSize x = k} *
          (cutProcessMeasure (n - k)).real
            {ω' : CutProcessSpace (n - k) | deletionCuts (n - k) ω' = i - 1} := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [measureReal_deletionCuts_eq_of_two_le hn (hj.trans (Finset.mem_Icc.mp hi).1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk2, hkn2⟩
    rw [oneCutMeasure_cutSubtreeSize_eq (by omega) k, ite_eq_left ⟨hk2, by omega⟩]
    congr 1; ring
  rw [hsum_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rcases Finset.mem_Icc.mp hk with ⟨hk2, hkn2⟩
  let _instPnk : IsProbabilityMeasure (cutProcessMeasure (n - k)) :=
    isProbabilityMeasure_cutProcessMeasure (by omega)
  rw [← Finset.mul_sum]; congr 1
  have hpart_nk : {ω' : CutProcessSpace (n - k) | j - 1 ≤ deletionCuts (n - k) ω'} =
      ⋃ i ∈ Finset.Icc j n,
        {ω' : CutProcessSpace (n - k) | deletionCuts (n - k) ω' = i - 1} := by
    ext ω'; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
    refine ⟨fun hle ↦ ⟨deletionCuts (n - k) ω' + 1, ⟨by omega, ?_⟩, by omega⟩,
      fun ⟨i, hi, heq⟩ ↦ by omega⟩
    have := deletionCuts_le_sub_one (n := n - k) (by omega) ω'; omega
  have hdisj_nk : Set.PairwiseDisjoint (Finset.Icc j n : Set ℕ)
      (fun i ↦ {ω' : CutProcessSpace (n - k) | deletionCuts (n - k) ω' = i - 1}) :=
    fun i₁ hi₁ i₂ hi₂ hne ↦ Set.disjoint_left.mpr fun ω' h1 h2 ↦ by
      have h1' := (Finset.mem_Icc.mp hi₁).1; have h2' := (Finset.mem_Icc.mp hi₂).1
      exact hne (by
        change deletionCuts (n - k) ω' = i₁ - 1 at h1
        change deletionCuts (n - k) ω' = i₂ - 1 at h2; omega)
  rw [hpart_nk, measureReal_biUnion_finset hdisj_nk
    (fun i _ ↦ (measurable_deletionCuts (n - k)) (measurableSet_singleton (i - 1)))]

/-- **Theorem 1.5 (`\label{thm: domination}`, tail-probability form)**:
for all `n j : ℕ`, $\mathbf{P}(K_n \ge j) \le \mathbf{P}(J_n \ge j)$. -/
theorem measureReal_le_deletionCuts_le_harmonicBarrierJumps (n j : ℕ) :
    (cutProcessMeasure n).real {ω : CutProcessSpace n | j ≤ deletionCuts n ω} ≤
      harmonicWalkMeasure.real {ω : HarmonicWalkSpace | j ≤ harmonicBarrierJumps n ω} := by
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · have hemp : {ω : CutProcessSpace 0 | j ≤ deletionCuts 0 ω} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        obtain ⟨⟨_, _, _⟩⟩ := ω.1.2.nonempty; omega
      rw [hemp, measureReal_empty]; exact measureReal_nonneg
    · let _instP : IsProbabilityMeasure (cutProcessMeasure n) :=
        isProbabilityMeasure_cutProcessMeasure (Nat.pos_of_ne_zero hn0)
      rcases j with _ | j
      · rw [show {ω : CutProcessSpace n | 0 ≤ deletionCuts n ω} = Set.univ by ext; simp,
          show {ω : HarmonicWalkSpace | 0 ≤ harmonicBarrierJumps n ω} = Set.univ by ext; simp,
          probReal_univ, probReal_univ]
      · rcases lt_or_ge n 2 with hn1 | hn2
        · obtain rfl : n = 1 := by omega
          have hemp : {ω : CutProcessSpace 1 | j + 1 ≤ deletionCuts 1 ω} = ∅ := by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
              deletionCuts_one]; omega
          rw [hemp, measureReal_empty]; exact measureReal_nonneg
        · rcases j with _ | j
          · rw [measureReal_one_le_harmonicBarrierJumps hn2]; exact measureReal_le_one
          · rcases lt_or_ge n 4 with hn3 | hn4
            · have hemp : {ω : CutProcessSpace n | j + 2 ≤ deletionCuts n ω} = ∅ := by
                ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                have h1 : deletionCuts n ω = 1 := by
                  rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl
                  · exact deletionCuts_two ω
                  · exact deletionCuts_three ω
                omega
              rw [hemp, measureReal_empty]; exact measureReal_nonneg
            · have hj2 : 2 ≤ j + 2 := by omega
              rw [measureReal_le_deletionCuts_of_two_le hn4 hj2,
                measureReal_le_harmonicBarrierJumps_of_two_le hn4 hj2]
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rcases Finset.mem_Icc.mp hk with ⟨hk2, hkn2⟩
              exact mul_le_mul (cond_harmonicJump_ge_cutSize hk2 (by omega))
                (ih (n - k) (by omega) (j + 2 - 1)) measureReal_nonneg measureReal_nonneg

private lemma isStochasticallyDominated_nat_of_tail_le {μ ν : Measure ℕ}
    (hmass : μ Set.univ = ν Set.univ)
    (htail : ∀ j : ℕ, μ {k : ℕ | j ≤ k} ≤ ν {k : ℕ | j ≤ k}) :
    ProbabilityTheory.IsStochasticallyDominated μ ν := by
  rw [ProbabilityTheory.isStochasticallyDominated_iff]
  refine ⟨hmass, fun U _ hU_upper ↦ ?_⟩
  rcases Set.eq_empty_or_nonempty U with rfl | hUne
  · simp
  · let j : ℕ := sInf U
    have hU_eq : U = {k : ℕ | j ≤ k} := by
      ext k; exact ⟨fun hk ↦ Nat.sInf_le hk, fun hjk ↦ hU_upper hjk (Nat.sInf_mem hUne)⟩
    rw [hU_eq]; exact htail j

/-- **Theorem 1.5 (`\label{thm: domination}`, stochastic dominance on `ℕ`)**:
for `1 ≤ n`, `harmonicWalkMeasure.map (harmonicBarrierJumps n)` stochastically dominates
`(cutProcessMeasure n).map (deletionCuts n)`. Here `1 ≤ n` ensures `CutProcessSpace n` is
nonempty so `cutProcessMeasure n` is a probability measure. -/
theorem isStochasticallyDominated_deletionCuts_harmonicBarrierJumps {n : ℕ} (hn : 1 ≤ n) :
    ProbabilityTheory.IsStochasticallyDominated
      ((cutProcessMeasure n).map (deletionCuts n))
      (harmonicWalkMeasure.map (harmonicBarrierJumps n)) := by
  let _instP : IsProbabilityMeasure (cutProcessMeasure n) :=
    isProbabilityMeasure_cutProcessMeasure hn
  refine isStochasticallyDominated_nat_of_tail_le ?_ fun j ↦ ?_
  · rw [Measure.map_apply (measurable_deletionCuts n) MeasurableSet.univ,
      Measure.map_apply (measurable_harmonicBarrierJumps n) MeasurableSet.univ,
      Set.preimage_univ, Set.preimage_univ, measure_univ, measure_univ]
  · rw [← ENNReal.ofReal_toReal (measure_ne_top ((cutProcessMeasure n).map (deletionCuts n)) _),
      ← ENNReal.ofReal_toReal (measure_ne_top (harmonicWalkMeasure.map (harmonicBarrierJumps n)) _),
      ← Measure.real_def, ← Measure.real_def,
      map_measureReal_apply (measurable_deletionCuts n) MeasurableSet.of_discrete,
      map_measureReal_apply (measurable_harmonicBarrierJumps n) MeasurableSet.of_discrete]
    exact ENNReal.ofReal_le_ofReal (measureReal_le_deletionCuts_le_harmonicBarrierJumps n j)

/-- **Theorem 1.5 (`\label{thm: domination}`, monotone coupling on `ℕ × ℕ`)**:
for `1 ≤ n`, there exists a monotone coupling `π` on `ℕ × ℕ` with marginals
`(cutProcessMeasure n).map (deletionCuts n)` and `harmonicWalkMeasure.map (harmonicBarrierJumps n)`,
concentrated on `{(k, j) | k ≤ j}`. -/
theorem exists_isMonotoneCoupling_deletionCuts_harmonicBarrierJumps {n : ℕ} (hn : 1 ≤ n) :
    ∃ π : Measure (ℕ × ℕ),
      ProbabilityTheory.IsMonotoneCoupling π
        ((cutProcessMeasure n).map (deletionCuts n))
        (harmonicWalkMeasure.map (harmonicBarrierJumps n)) := by
  let _instP : IsProbabilityMeasure (cutProcessMeasure n) :=
    isProbabilityMeasure_cutProcessMeasure hn
  let trunc : ℕ → Fin (n + 2) := fun k ↦ ⟨min k (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩
  let f₁ : CutProcessSpace n → Fin (n + 2) := trunc ∘ deletionCuts n
  let f₂ : HarmonicWalkSpace → Fin (n + 2) := trunc ∘ harmonicBarrierJumps n
  have hf₁_meas : Measurable f₁ := Measurable.of_discrete.comp (measurable_deletionCuts n)
  have hf₂_meas : Measurable f₂ := Measurable.of_discrete.comp (measurable_harmonicBarrierJumps n)
  let μF : Measure (Fin (n + 2)) := (cutProcessMeasure n).map f₁
  let νF : Measure (Fin (n + 2)) := harmonicWalkMeasure.map f₂
  let _instPμ : IsProbabilityMeasure μF :=
    (Measure.isProbabilityMeasure_map_iff hf₁_meas.aemeasurable).mpr _instP
  let _instPν : IsProbabilityMeasure νF :=
    (Measure.isProbabilityMeasure_map_iff hf₂_meas.aemeasurable).mpr inferInstance
  have hdomF : ProbabilityTheory.IsStochasticallyDominated μF νF := by
    rw [ProbabilityTheory.isStochasticallyDominated_iff]
    refine ⟨by simp [measure_univ], fun U _ hU_upper ↦ ?_⟩
    rcases Set.eq_empty_or_nonempty U with rfl | hUne
    · simp
    · let j : ℕ := sInf (Fin.val '' U)
      obtain ⟨x₀, hx₀U, hx₀_val⟩ := Nat.sInf_mem (hUne.image Fin.val)
      have hU_eq : U = {x : Fin (n + 2) | j ≤ x.1} := by
        ext x; exact ⟨fun hx ↦ Nat.sInf_le ⟨x, hx, rfl⟩,
          fun hle ↦ hU_upper (Fin.le_def.mpr (hx₀_val ▸ hle)) hx₀U⟩
      have hj_le : j ≤ n + 1 := by have := x₀.2; omega
      have hpre₁ : f₁ ⁻¹' U = {ω : CutProcessSpace n | j ≤ deletionCuts n ω} := by
        ext ω; simp only [Set.mem_preimage, hU_eq, Set.mem_ofPred_eq, Function.comp_apply, f₁,
          trunc]; omega
      have hpre₂ : f₂ ⁻¹' U = {ω : HarmonicWalkSpace | j ≤ harmonicBarrierJumps n ω} := by
        ext ω; simp only [Set.mem_preimage, hU_eq, Set.mem_ofPred_eq, Function.comp_apply, f₂,
          trunc]; omega
      rw [Measure.map_apply hf₁_meas MeasurableSet.of_discrete,
        Measure.map_apply hf₂_meas MeasurableSet.of_discrete, hpre₁, hpre₂]
      have hle := ENNReal.ofReal_le_ofReal
        (measureReal_le_deletionCuts_le_harmonicBarrierJumps n j)
      simpa only [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hle
  obtain ⟨πF, hπF⟩ :=
    (ProbabilityTheory.exists_isMonotoneCoupling_iff_isStochasticallyDominated (μ := μF)
      (ν := νF)).mpr hdomF
  have hg_mono : Monotone (Fin.val : Fin (n + 2) → ℕ) := fun _ _ h ↦ h
  have hπ := hπF.map hg_mono Measurable.of_discrete MeasurableSet.of_discrete
  have hμF_map : μF.map Fin.val = (cutProcessMeasure n).map (deletionCuts n) := by
    rw [Measure.map_map Measurable.of_discrete hf₁_meas]; congr 1; ext ω
    change min (deletionCuts n ω) (n + 1) = deletionCuts n ω
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp
    · exact min_eq_left ((deletionCuts_le_sub_one hn2 ω).trans (by omega))
  have hνF_map : νF.map Fin.val = harmonicWalkMeasure.map (harmonicBarrierJumps n) := by
    rw [Measure.map_map Measurable.of_discrete hf₂_meas]
    refine Measure.map_congr ?_
    filter_upwards [ae_harmonicBarrierJumps_le n] with ω hω
    exact min_eq_left (hω.trans (Nat.le_succ n))
  rw [hμF_map, hνF_map] at hπ
  exact ⟨πF.map (Prod.map Fin.val Fin.val), hπ⟩

/-! ### 4. Small-`n` Law Equality and Strict Domination Witness (`n = 4`) -/

private lemma map_eq_dirac_of_measureReal_eq_one {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → α} (hf : Measurable f) (c : α) (h1 : μ.real {ω | f ω = c} = 1) :
    μ.map f = Measure.dirac c := by
  rw [Measure.map_congr (ae_of_measureReal_eq_one (hf (measurableSet_singleton c)) h1),
    Measure.map_const, measure_univ, one_smul]

/-- For `n ≤ 1`, the pushforward law of `harmonicBarrierJumps n` is `Measure.dirac 0`. -/
theorem map_harmonicBarrierJumps_of_le_one {n : ℕ} (hn : n ≤ 1) :
    harmonicWalkMeasure.map (harmonicBarrierJumps n) = Measure.dirac 0 :=
  map_eq_dirac_of_measureReal_eq_one (measurable_harmonicBarrierJumps n) 0
    (measureReal_eq_one_of_ae (ae_harmonicBarrierJumps_of_le_one hn))

/-- At `n = 0`, `Measure.dirac 0` (the deterministic convention $K_0 = 0$) is stochastically
dominated by `harmonicWalkMeasure.map (harmonicBarrierJumps 0)`. -/
theorem isStochasticallyDominated_dirac_zero_harmonicBarrierJumps_zero :
    ProbabilityTheory.IsStochasticallyDominated (Measure.dirac 0)
      (harmonicWalkMeasure.map (harmonicBarrierJumps 0)) := by
  rw [map_harmonicBarrierJumps_of_le_one (n := 0) (by decide)]
  exact ProbabilityTheory.IsStochasticallyDominated.refl _

/-- For `1 ≤ n ≤ 3`, $K_n$ and $J_n$ have identical pushforward laws (`Measure.dirac 0` at `n = 1`,
`Measure.dirac 1` at `n = 2, 3`; `Arxive2.tex:487`). -/
theorem map_deletionCuts_eq_map_harmonicBarrierJumps_of_le_three {n : ℕ}
    (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    (cutProcessMeasure n).map (deletionCuts n) =
      harmonicWalkMeasure.map (harmonicBarrierJumps n) := by
  let _instP : IsProbabilityMeasure (cutProcessMeasure n) :=
    isProbabilityMeasure_cutProcessMeasure hn1
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · rw [map_harmonicBarrierJumps_of_le_one (n := 1) (by decide)]
    exact map_eq_dirac_of_measureReal_eq_one (measurable_deletionCuts 1) 0
      (measureReal_eq_one_of_ae (Filter.Eventually.of_forall deletionCuts_one))
  · have hJ : harmonicWalkMeasure.map (harmonicBarrierJumps n) = Measure.dirac 1 :=
      map_eq_dirac_of_measureReal_eq_one (measurable_harmonicBarrierJumps n) 1
        (measureReal_harmonicBarrierJumps_eq_one_of_le_three hn2 hn3)
    have hK : (cutProcessMeasure n).map (deletionCuts n) = Measure.dirac 1 :=
      map_eq_dirac_of_measureReal_eq_one (measurable_deletionCuts n) 1
        (measureReal_eq_one_of_ae (Filter.Eventually.of_forall fun ω ↦ by
          rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl
          · exact deletionCuts_two ω
          · exact deletionCuts_three ω))
    rw [hK, hJ]

/-- Explicit value $\mathbf{P}(K_4 \ge 2) = 2/9$. -/
theorem measureReal_deletionCuts_four_two :
    (cutProcessMeasure 4).real {ω : CutProcessSpace 4 | 2 ≤ deletionCuts 4 ω} = 2 / 9 := by
  rw [measureReal_le_deletionCuts_of_two_le (by decide) (by decide)]
  simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton]
  let _instP2 : IsProbabilityMeasure (cutProcessMeasure 2) :=
    isProbabilityMeasure_cutProcessMeasure (by decide)
  rw [oneCutMeasure_cutSubtreeSize_eq (by decide) 2, ite_eq_left (by decide),
    show {ω' : CutProcessSpace 2 | 1 ≤ deletionCuts 2 ω'} = Set.univ by
      ext ω'; simp [deletionCuts_two], probReal_univ, mul_one]
  norm_num [harmonic]

/-- Explicit value $\mathbf{P}(J_4 \ge 2) = 10/23$. -/
theorem measureReal_harmonicBarrierJumps_four_two :
    harmonicWalkMeasure.real {ω : HarmonicWalkSpace | 2 ≤ harmonicBarrierJumps 4 ω} = 10 / 23 := by
  rw [measureReal_le_harmonicBarrierJumps_of_two_le (by decide) (by decide)]
  simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton]
  rw [ProbabilityTheory.cond_real_of_subset MeasurableSet.of_discrete
      (Set.singleton_subset_iff.mpr (by decide)),
    harmonicJumpMeasure_real_singleton, harmonicJumpMass_of_two_le (by decide),
    harmonicJumpMeasure_real_Iic (by decide),
    measureReal_one_le_harmonicBarrierJumps (by decide), mul_one]
  norm_num [harmonic]

/-- Non-vacuity and strictness witness at `n = 4`: $\mathbf{P}(K_4 \ge 2) = 2/9 < 10/23 =
\mathbf{P}(J_4 \ge 2)$, so `harmonicWalkMeasure.map (harmonicBarrierJumps 4)` strictly
dominates `(cutProcessMeasure 4).map (deletionCuts 4)`. -/
theorem strict_domination_witness_four :
    (cutProcessMeasure 4).real {ω : CutProcessSpace 4 | 2 ≤ deletionCuts 4 ω} <
      harmonicWalkMeasure.real {ω : HarmonicWalkSpace | 2 ≤ harmonicBarrierJumps 4 ω} ∧
    (cutProcessMeasure 4).map (deletionCuts 4) ≠
      harmonicWalkMeasure.map (harmonicBarrierJumps 4) := by
  have hlt : (cutProcessMeasure 4).real {ω : CutProcessSpace 4 | 2 ≤ deletionCuts 4 ω} <
      harmonicWalkMeasure.real {ω : HarmonicWalkSpace | 2 ≤ harmonicBarrierJumps 4 ω} := by
    rw [measureReal_deletionCuts_four_two, measureReal_harmonicBarrierJumps_four_two]; norm_num
  refine ⟨hlt, fun heq ↦ hlt.ne ?_⟩
  have hmap := congrArg (fun μ : Measure ℕ ↦ μ.real {k : ℕ | 2 ≤ k}) heq
  rwa [map_measureReal_apply (measurable_deletionCuts 4) MeasurableSet.of_discrete,
    map_measureReal_apply (measurable_harmonicBarrierJumps 4) MeasurableSet.of_discrete] at hmap

end Papers.arxiv_2408_05168
