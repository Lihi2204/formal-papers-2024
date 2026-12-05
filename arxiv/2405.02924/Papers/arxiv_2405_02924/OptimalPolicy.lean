module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomeng Chen, Aimin Li, Shaohua Wu,
   "Optimal Sampling for Uncertainty-of-Information Minimization in a Remote Monitoring System",
   arXiv:2405.02924, https://arxiv.org/abs/2405.02924. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Xiaomeng Chen, Aimin Li, Shaohua Wu,
"Optimal Sampling for Uncertainty-of-Information Minimization in a Remote Monitoring System",
arXiv:2405.02924 (v1), https://arxiv.org/abs/2405.02924.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2405_02924/README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2405_02924.PolicyEvaluation
public import Papers.arxiv_2405_02924.Theorem1Errata

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Repaired Optimal Sampling Policy, RVI Contraction, Dinkelbach Method, and Bisec-RVI

This module proves the unrestricted repaired optimality theorem for the semi-Markov decision
process (SMDP) of Section III-B, Appendix B, and Appendix D of Xiaomeng Chen, Aimin Li, and
Shaohua Wu, *"Optimal Sampling for Uncertainty-of-Information Minimization in a Remote Monitoring
System"* (`arXiv:2405.02924v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

For every Markov source satisfying `IsValidMarkovSource p q`, every delay distribution satisfying
`IsValidDelayPMF ν`, and every parameter $\beta < H(\omega^*)$, the Bellman operator reduces to a
one-dimensional scalar contraction on the post-delay value span $\Delta = \mathbb{E}[V(1 -
q^{(Y)})] - \mathbb{E}[V(p^{(Y)})]$ with contraction factor $1 - 2\,\mathrm{beliefMargin}(p, q)
< 1$. This establishes bounded Bellman and $p$-anchored RVI solutions, constructive RVI convergence
from any bounded initialization, Dinkelbach root uniqueness and sign equivalences, global
optimality over all non-stationary finite-mean policies, geometric convergence of `Bisec-RVI`, and
the exact identity `smdpOptAvgUoI (7 / 10) (19 / 20) (diracDelayPMF 1) = pOpt_fig3_unit`.

## Main declarations

* `Papers.arxiv_2405_02924.smdpActionObj`, `smdpParamVal`, `smdpSpanMap`,
  `contractingWith_smdpSpanMap`, `smdpFixedSpan`, `smdpGain`, `smdpRelVal`, `smdpAnchoredRelVal`,
  `satisfiesUnanchoredMDPBellman_smdpRelVal`, `satisfiesAnchoredRVI_smdpAnchoredRelVal`: 1D
  contraction and existence of bounded Bellman and $p$-anchored RVI solutions (`\label{b-11}`–
  `\label{b-14}`).
* `Papers.arxiv_2405_02924.smdpGreedyPolicy`, `isFiniteMeanWait_smdpGreedyPolicy`,
  `rviGainEst`, `rviStep`, `tendsto_rviGainEst`, `tendsto_rviStep_iterate`: greedy stationary
  policies and constructive RVI convergence from any bounded initialization.
* `Papers.arxiv_2405_02924.existsUnique_smdpGain_eq_zero`, `smdpOptAvgUoI`,
  `smdpDinkelbach_lt_iff`, `smdpDinkelbach_le_iff`, `smdpDinkelbach_gt_iff`,
  `smdpDinkelbach_ge_iff`, `smdpDinkelbach_eq_zero_iff`: Dinkelbach fractional-programming
  characterization and unique root $\bar{p}_{\mathrm{opt}}$.
* `Papers.arxiv_2405_02924.theorem1_repaired_bellman`, `smdpOptPolicy`,
  `theorem1_repaired_global_optimality`, `smdpBisecObj`, `abs_bisecApprox_sub_smdpOptAvgUoI_le`,
  `tendsto_bisecApprox_smdpOptAvgUoI`, `smdpOptAvgUoI_fig3_unit`,
  `theorem1_repaired_nonvacuous_fig1_twoPoint`: repaired **Theorem 1** (`\label{theorem1}`,
  `\label{eqtheo1-1}`–`\label{eqtheorem1}`), `Bisec-RVI` convergence, Fig. 3 exact verification,
  and non-vacuity witness.

## Source correspondence

* `\label{section III}`, `\label{eqtheo1-1}`–`\label{eqtheorem1}` (Section
  III-B, lines 305–343): `theorem1_repaired_bellman`, `theorem1_repaired_global_optimality`, and
  `smdpOptAvgUoI_fig3_unit`.
* `\label{Algorithm 1}` (lines 347–364): `rviStep`, `rviGainEst`, `tendsto_rviGainEst`,
  `tendsto_rviStep_iterate`, `smdpBisecObj`, `abs_bisecApprox_sub_smdpOptAvgUoI_le`, and
  `tendsto_bisecApprox_smdpOptAvgUoI`.
* `\label{b-11}`–`\label{b-14}` (Appendix B, lines 603–630):
  `satisfiesUnanchoredMDPBellman_smdpRelVal`, `satisfiesAnchoredRVI_smdpAnchoredRelVal`.
* `\label{lemma2}`, `\label{D}` (Appendix B Lemma 2, lines 632–642; Appendix D, lines 811–855):
  `smdpGain_sub_le`, `smdpGain_strictAntiOn`, `concaveOn_smdpGain`, `continuousOn_smdpGain`,
  `existsUnique_smdpGain_eq_zero`, and `smdpDinkelbach_*_iff`.

## Formalization Notes

Repairs the Case-1 transition-exponent shift in `document.tex:324-325, 335-336, 536-540, 555-556,
591-595, 607-608, 625-626, 672-673` (`\tau^{Z_{i+1}}(\omega)` instead of
`\tau^{Z_{i+1}+Y_{i+1}}(\omega)`); see `Papers/arxiv_2405_02924/Theorem1Errata.lean`
(`theorem1_paperBellman_lt_opt`, `theorem1_paperBellman_not_exists_at_opt`) and
`Papers/arxiv_2405_02924/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2405_02924

open Filter
open scoped Topology ENNReal

/-! ### 1. Clamping Helpers and One-Dimensional Scalar Contraction -/

private noncomputable def clampUnit (V : ℝ → ℝ) (ω : ℝ) : ℝ :=
  if ω ∈ Set.Icc (0 : ℝ) 1 then V ω else 0

private lemma clampUnit_eq_of_mem_Icc (V : ℝ → ℝ) {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1) :
    clampUnit V ω = V ω := by simp only [clampUnit, hω, ↓reduceIte]

private lemma clampUnit_bdd {V : ℝ → ℝ} (hV : ∃ M, ∀ ω ∈ Set.Icc (0 : ℝ) 1, |V ω| ≤ M) :
    ∃ M, ∀ x : ℝ, |clampUnit V x| ≤ M := by
  rcases hV with ⟨M, hM⟩
  refine ⟨max M 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [clampUnit_eq_of_mem_Icc V hx]; exact (hM x hx).trans (le_max_left _ _)
  · simp only [clampUnit, hx, ↓reduceIte, abs_zero]; exact le_max_right _ _

private lemma beliefAtAge_mem_Icc {p q : ℝ} (h : IsValidMarkovSource p q) (s : Fin 2) (y : ℕ) :
    beliefAtAge p q s y ∈ Set.Icc (0 : ℝ) 1 :=
  reachableBeliefs_subset_Icc h (beliefAtAge_mem_reachableBeliefs p q s y)

private lemma mem_Icc_zero_one_of_margin {p q : ℝ} (h : IsValidMarkovSource p q) {ω : ℝ}
    (hω : ω ∈ Set.Icc (beliefMargin p q) (1 - beliefMargin p q)) : ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(beliefMargin_pos h).le.trans hω.1, hω.2.trans (by linarith [beliefMargin_pos h])⟩

private lemma expectedPostDelayVal_congr_Icc {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    {U V : ℝ → ℝ} (hUV : ∀ ω ∈ Set.Icc (0 : ℝ) 1, U ω = V ω) (s : Fin 2) :
    expectedPostDelayVal p q ν U s = expectedPostDelayVal p q ν V s := by
  rw [expectedPostDelayVal_def, expectedPostDelayVal_def]
  congr 1; ext y; rw [hUV _ (beliefAtAge_mem_Icc h s y)]

private lemma expectedRelFutureVal_congr_Icc {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    {U V : ℝ → ℝ} (hUV : ∀ ω ∈ Set.Icc (0 : ℝ) 1, U ω = V ω) (ω : ℝ) (Z : ℕ) :
    expectedRelFutureVal p q ν U ω Z = expectedRelFutureVal p q ν V ω Z := by
  rw [expectedRelFutureVal_def, expectedRelFutureVal_def]; congr 1; ext y
  rw [hUV _ (by simpa [beliefAtAge_one] using beliefAtAge_mem_Icc h 1 y),
    hUV _ (by simpa [beliefAtAge_zero] using beliefAtAge_mem_Icc h 0 y)]

private lemma bellmanActionObj_congr_Icc {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    {U V : ℝ → ℝ} (hUV : ∀ ω ∈ Set.Icc (0 : ℝ) 1, U ω = V ω) (ω β : ℝ) (Z : ℕ) :
    bellmanActionObj p q ν U ω β Z = bellmanActionObj p q ν V ω β Z := by
  rw [bellmanActionObj_def, bellmanActionObj_def, expectedRelFutureVal_congr_Icc h ν hUV]

private lemma bellmanActionObj_clampUnit {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    (V : ℝ → ℝ) (ω β : ℝ) (Z : ℕ) :
    bellmanActionObj p q ν (clampUnit V) ω β Z = bellmanActionObj p q ν V ω β Z :=
  bellmanActionObj_congr_Icc h ν (fun _ hω ↦ clampUnit_eq_of_mem_Icc V hω) ω β Z

private lemma summable_expectedPostDelayVal_of_bdd_Icc {p q : ℝ} (h : IsValidMarkovSource p q)
    (ν : PMF ℕ) {V : ℝ → ℝ} (hV : ∃ M, ∀ ω ∈ Set.Icc (0 : ℝ) 1, |V ω| ≤ M) (s : Fin 2) :
    Summable (fun y : ℕ ↦ (ν y).toReal * V (beliefAtAge p q s y)) :=
  (summable_expectedPostDelayVal p q ν (clampUnit_bdd hV) s).congr fun y ↦ by
    rw [clampUnit_eq_of_mem_Icc V (beliefAtAge_mem_Icc h s y)]

private lemma expectedPostDelayVal_sub_const_of_bdd_Icc {p q : ℝ} (h : IsValidMarkovSource p q)
    (ν : PMF ℕ) {V : ℝ → ℝ} (hV : ∃ M, ∀ ω ∈ Set.Icc (0 : ℝ) 1, |V ω| ≤ M) (c : ℝ) (s : Fin 2) :
    expectedPostDelayVal p q ν (fun ω ↦ V ω - c) s = expectedPostDelayVal p q ν V s - c := by
  rw [expectedPostDelayVal_def, expectedPostDelayVal_def]
  have hsV := summable_expectedPostDelayVal_of_bdd_Icc h ν hV s
  have hsc : Summable (fun y : ℕ ↦ (ν y).toReal * c) := (summable_pmf_toReal ν).mul_right c
  have hfun : (fun y : ℕ ↦ (ν y).toReal * (V (beliefAtAge p q s y) - c)) =
      fun y : ℕ ↦ (ν y).toReal * V (beliefAtAge p q s y) - (ν y).toReal * c := by ext y; ring
  rw [hfun, hsV.tsum_sub hsc, tsum_mul_right, tsum_pmf_toReal_eq_one, one_mul]

private lemma expectedRelFutureVal_eq_convex_comb_of_bdd_Icc {p q : ℝ} (h : IsValidMarkovSource p q)
    (ν : PMF ℕ) {V : ℝ → ℝ} (hV : ∃ M, ∀ ω ∈ Set.Icc (0 : ℝ) 1, |V ω| ≤ M) (ω : ℝ) (Z : ℕ) :
    expectedRelFutureVal p q ν V ω Z =
      beliefEvol p q Z ω * expectedPostDelayVal p q ν V 1 +
        (1 - beliefEvol p q Z ω) * expectedPostDelayVal p q ν V 0 := by
  rw [← expectedRelFutureVal_congr_Icc h ν (fun _ hω ↦ clampUnit_eq_of_mem_Icc V hω),
    ← expectedPostDelayVal_congr_Icc h ν (fun _ hω ↦ clampUnit_eq_of_mem_Icc V hω) 1,
    ← expectedPostDelayVal_congr_Icc h ν (fun _ hω ↦ clampUnit_eq_of_mem_Icc V hω) 0]
  exact expectedRelFutureVal_eq_convex_comb ν (clampUnit_bdd hV) ω Z

private lemma abs_mul_le_of_mem_Icc {x Δ : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : |x * Δ| ≤ |Δ| := by
  rw [abs_mul, abs_of_nonneg hx.1]
  simpa using mul_le_mul_of_nonneg_right hx.2 (abs_nonneg Δ)

/-- Reduced one-dimensional action objective $c(\omega, Z, \beta) + \tau^Z(\omega)\,\Delta$
parameterized by the scalar post-delay value span $\Delta$. -/
noncomputable def smdpActionObj (p q : ℝ) (ν : PMF ℕ) (Δ β ω : ℝ) (Z : ℕ) : ℝ :=
  stageCost p q ν ω Z β + beliefEvol p q Z ω * Δ

/-- Definitional unfolding of `smdpActionObj`. -/
theorem smdpActionObj_def (p q : ℝ) (ν : PMF ℕ) (Δ β ω : ℝ) (Z : ℕ) :
    smdpActionObj p q ν Δ β ω Z = stageCost p q ν ω Z β + beliefEvol p q Z ω * Δ := by rfl

/-- Reduced one-dimensional parametric value function
$W(\Delta, \beta, \omega) = \inf_{Z \in \mathbb{N}} (c(\omega, Z, \beta) + \tau^Z(\omega)\Delta)$.
-/
noncomputable def smdpParamVal (p q : ℝ) (ν : PMF ℕ) (Δ β ω : ℝ) : ℝ :=
  ⨅ Z : ℕ, smdpActionObj p q ν Δ β ω Z

/-- Definitional unfolding of `smdpParamVal`. -/
theorem smdpParamVal_def (p q : ℝ) (ν : PMF ℕ) (Δ β ω : ℝ) :
    smdpParamVal p q ν Δ β ω = ⨅ Z : ℕ, smdpActionObj p q ν Δ β ω Z := by rfl

/-- For $\beta < H(\omega^*)$ and any scalar span $\Delta$, there exists a uniform waiting-time
bound $K \in \mathbb{N}$ such that for every belief $\omega \in [0, 1]$, the infimum
`smdpParamVal p q ν Δ β ω` is attained at some $Z \le K$. -/
theorem exists_uniform_smdpParamVal_attained {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q)) (Δ : ℝ) :
    ∃ K : ℕ, ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      ∃ Z : ℕ, Z ≤ K ∧ smdpActionObj p q ν Δ β ω Z = smdpParamVal p q ν Δ β ω ∧
        ∀ Z' : ℕ, smdpActionObj p q ν Δ β ω Z ≤ smdpActionObj p q ν Δ β ω Z' := by
  obtain ⟨ε, C, hε, hlb⟩ := stageCost_linear_lower_bound h hν hβ
  obtain ⟨K, hK⟩ := exists_nat_gt (((1 - β) * expectedDelay ν + C + 2 * |Δ|) / ε)
  refine ⟨K, fun ω hω ↦ ?_⟩
  have h0_le : smdpActionObj p q ν Δ β ω 0 ≤ (1 - β) * expectedDelay ν + |Δ| := by
    rw [smdpActionObj_def, beliefEvol_zero h.add_ne_zero]
    have hsc := stageCost_le_of_mem_Icc h hν hω 0 β
    simp only [Nat.cast_zero, zero_add] at hsc
    linarith [(abs_le.mp (abs_mul_le_of_mem_Icc hω (Δ := Δ))).2]
  have htail : ∀ Z : ℕ, K < Z → smdpActionObj p q ν Δ β ω 0 < smdpActionObj p q ν Δ β ω Z :=
    fun Z hKZ ↦ by
      have hεZ : (1 - β) * expectedDelay ν + C + 2 * |Δ| < ε * (Z : ℝ) := by
        have := (div_lt_iff₀ hε).mp (hK.trans (Nat.cast_lt.mpr hKZ)); linarith
      have hbe := beliefEvol_mem_Icc h.p_pos h.p_lt_one h.q_pos h.q_lt_one hω Z
      have hZ_ge : ε * (Z : ℝ) - C - |Δ| ≤ smdpActionObj p q ν Δ β ω Z := by
        rw [smdpActionObj_def]
        linarith [hlb ω hω Z, (abs_le.mp (abs_mul_le_of_mem_Icc hbe (Δ := Δ))).1]
      linarith
  obtain ⟨Z₀, hZ₀_mem, hZ₀_min⟩ := Finset.exists_min_image (Finset.range (K + 1))
    (smdpActionObj p q ν Δ β ω) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
  have hZ₀_all : ∀ Z' : ℕ, smdpActionObj p q ν Δ β ω Z₀ ≤ smdpActionObj p q ν Δ β ω Z' :=
    fun Z' ↦ by
      by_cases hle : Z' ≤ K
      · exact hZ₀_min Z' (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hle))
      · exact (hZ₀_min 0 (Finset.mem_range.mpr (Nat.zero_lt_succ K))).trans
          (htail Z' (Nat.lt_of_not_ge hle)).le
  have hleast : IsLeast (Set.range (smdpActionObj p q ν Δ β ω)) (smdpActionObj p q ν Δ β ω Z₀) :=
    ⟨⟨Z₀, rfl⟩, by rintro _ ⟨Z', rfl⟩; exact hZ₀_all Z'⟩
  exact ⟨Z₀, Nat.lt_succ_iff.mp (Finset.mem_range.mp hZ₀_mem),
    by rw [smdpParamVal_def]; exact hleast.csInf_eq.symm, hZ₀_all⟩

/-- For every belief $\omega \in [0, 1]$, `smdpParamVal p q ν Δ β ω` is the least element of the
range of `smdpActionObj p q ν Δ β ω`. -/
theorem isLeast_range_smdpActionObj {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q))
    (Δ : ℝ) {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast (Set.range (smdpActionObj p q ν Δ β ω)) (smdpParamVal p q ν Δ β ω) := by
  obtain ⟨_, hatt⟩ := exists_uniform_smdpParamVal_attained h hν hβ Δ
  obtain ⟨Z, _, hZeq, hZmin⟩ := hatt ω hω
  rw [← hZeq]; exact ⟨⟨Z, rfl⟩, by rintro _ ⟨Z', rfl⟩; exact hZmin Z'⟩

/-- For $\beta < H(\omega^*)$ and fixed $\Delta$, `smdpParamVal p q ν Δ β` is uniformly bounded on
$[0, 1]$. -/
theorem smdpParamVal_bdd_on_Icc {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q)) (Δ : ℝ) :
    ∃ M : ℝ, ∀ ω ∈ Set.Icc (0 : ℝ) 1, |smdpParamVal p q ν Δ β ω| ≤ M := by
  obtain ⟨ε, C, hε, hlb⟩ := stageCost_linear_lower_bound h hν hβ
  refine ⟨max (|C| + |Δ|) (|(1 - β) * expectedDelay ν| + |Δ|), fun ω hω ↦ ?_⟩
  have hleast := isLeast_range_smdpActionObj h hν hβ Δ hω
  obtain ⟨Z, hZeq⟩ := hleast.1
  have hbe := beliefEvol_mem_Icc h.p_pos h.p_lt_one h.q_pos h.q_lt_one hω Z
  have hlo : -(|C| + |Δ|) ≤ smdpParamVal p q ν Δ β ω := by
    rw [← hZeq, smdpActionObj_def]
    linarith [hlb ω hω Z, mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) Z),
      neg_le_neg (le_abs_self C), (abs_le.mp (abs_mul_le_of_mem_Icc hbe (Δ := Δ))).1]
  have hhi : smdpParamVal p q ν Δ β ω ≤ |(1 - β) * expectedDelay ν| + |Δ| := by
    have h0 := hleast.2 ⟨0, rfl⟩
    rw [smdpActionObj_def, beliefEvol_zero h.add_ne_zero] at h0
    have hsc := stageCost_le_of_mem_Icc h hν hω 0 β
    simp only [Nat.cast_zero, zero_add] at hsc
    linarith [le_abs_self ((1 - β) * expectedDelay ν),
      (abs_le.mp (abs_mul_le_of_mem_Icc hω (Δ := Δ))).2]
  exact abs_le.mpr ⟨by linarith [le_max_left (|C| + |Δ|) (|(1 - β) * expectedDelay ν| + |Δ|)],
    hhi.trans (le_max_right _ _)⟩

private lemma smdpParamVal_sub_bounds_of_Icc {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q))
    {ω a b Δ₁ Δ₂ : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1) (hΔ : Δ₁ ≤ Δ₂)
    (hbe : ∀ Z : ℕ, beliefEvol p q Z ω ∈ Set.Icc a b) :
    a * (Δ₂ - Δ₁) ≤ smdpParamVal p q ν Δ₂ β ω - smdpParamVal p q ν Δ₁ β ω ∧
      smdpParamVal p q ν Δ₂ β ω - smdpParamVal p q ν Δ₁ β ω ≤ b * (Δ₂ - Δ₁) := by
  have hl1 := isLeast_range_smdpActionObj h hν hβ Δ₁ hω
  have hl2 := isLeast_range_smdpActionObj h hν hβ Δ₂ hω
  obtain ⟨Z₁, hZ₁⟩ := hl1.1; obtain ⟨Z₂, hZ₂⟩ := hl2.1
  have hdiff : ∀ Z : ℕ, smdpActionObj p q ν Δ₂ β ω Z - smdpActionObj p q ν Δ₁ β ω Z =
      beliefEvol p q Z ω * (Δ₂ - Δ₁) := fun Z ↦ by rw [smdpActionObj_def, smdpActionObj_def]; ring
  constructor
  · linarith [hl1.2 ⟨Z₂, rfl⟩, mul_le_mul_of_nonneg_right (hbe Z₂).1 (sub_nonneg.mpr hΔ),
      hdiff Z₂, hZ₂]
  · linarith [hl2.2 ⟨Z₁, rfl⟩, mul_le_mul_of_nonneg_right (hbe Z₁).2 (sub_nonneg.mpr hΔ),
      hdiff Z₁, hZ₁]

/-- Margin increment bounds for `smdpParamVal` in the span parameter $\Delta$ on the invariant
belief interval $[\mathrm{beliefMargin}(p, q), 1 - \mathrm{beliefMargin}(p, q)]$. -/
theorem smdpParamVal_sub_bounds_of_mem_Icc_margin {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q))
    {ω : ℝ} (hω : ω ∈ Set.Icc (beliefMargin p q) (1 - beliefMargin p q))
    {Δ₁ Δ₂ : ℝ} (hΔ : Δ₁ ≤ Δ₂) :
    beliefMargin p q * (Δ₂ - Δ₁) ≤
        smdpParamVal p q ν Δ₂ β ω - smdpParamVal p q ν Δ₁ β ω ∧
      smdpParamVal p q ν Δ₂ β ω - smdpParamVal p q ν Δ₁ β ω ≤
        (1 - beliefMargin p q) * (Δ₂ - Δ₁) :=
  smdpParamVal_sub_bounds_of_Icc h hν hβ (mem_Icc_zero_one_of_margin h hω) hΔ
    (beliefEvol_mem_Icc_margin h hω)

/-- For every $\omega \in [0, 1]$, `smdpParamVal p q ν · β ω` is $1$-Lipschitz in the scalar span
$\Delta$. -/
theorem abs_smdpParamVal_sub_le {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q))
    {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1) (Δ₁ Δ₂ : ℝ) :
    |smdpParamVal p q ν Δ₂ β ω - smdpParamVal p q ν Δ₁ β ω| ≤ |Δ₂ - Δ₁| := by
  have haux : ∀ d₁ d₂ : ℝ, d₁ ≤ d₂ →
      |smdpParamVal p q ν d₂ β ω - smdpParamVal p q ν d₁ β ω| ≤ d₂ - d₁ := fun d₁ d₂ hd ↦ by
    obtain ⟨hlo, hhi⟩ := smdpParamVal_sub_bounds_of_Icc h hν hβ hω hd
      (beliefEvol_mem_Icc h.p_pos h.p_lt_one h.q_pos h.q_lt_one hω)
    rw [zero_mul] at hlo; rw [one_mul] at hhi; rw [abs_of_nonneg hlo]; exact hhi
  rcases le_total Δ₁ Δ₂ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact haux Δ₁ Δ₂ hle
  · rw [abs_sub_comm, abs_sub_comm Δ₂ Δ₁, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact haux Δ₂ Δ₁ hle

private lemma expectedPostDelayVal_smdpParamVal_sub_mem_Icc {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q))
    (s : Fin 2) (Δ₁ Δ₂ a b : ℝ)
    (hmem : ∀ y ∈ ν.support, smdpParamVal p q ν Δ₂ β (beliefAtAge p q s y) -
      smdpParamVal p q ν Δ₁ β (beliefAtAge p q s y) ∈ Set.Icc a b) :
    expectedPostDelayVal p q ν (smdpParamVal p q ν Δ₂ β) s -
      expectedPostDelayVal p q ν (smdpParamVal p q ν Δ₁ β) s ∈ Set.Icc a b := by
  have hs1 := summable_expectedPostDelayVal_of_bdd_Icc h ν (smdpParamVal_bdd_on_Icc h hν hβ Δ₁) s
  have hs2 := summable_expectedPostDelayVal_of_bdd_Icc h ν (smdpParamVal_bdd_on_Icc h hν hβ Δ₂) s
  have hsd : Summable (fun y : ℕ ↦ (ν y).toReal *
      (smdpParamVal p q ν Δ₂ β (beliefAtAge p q s y) -
        smdpParamVal p q ν Δ₁ β (beliefAtAge p q s y))) :=
    (hs2.sub hs1).congr fun y ↦ by ring
  rw [expectedPostDelayVal_def, expectedPostDelayVal_def, ← hs2.tsum_sub hs1,
    show (fun y : ℕ ↦ (ν y).toReal * smdpParamVal p q ν Δ₂ β (beliefAtAge p q s y) -
        (ν y).toReal * smdpParamVal p q ν Δ₁ β (beliefAtAge p q s y)) =
      fun y : ℕ ↦ (ν y).toReal * (smdpParamVal p q ν Δ₂ β (beliefAtAge p q s y) -
        smdpParamVal p q ν Δ₁ β (beliefAtAge p q s y)) by ext y; ring]
  exact tsum_pmf_mem_Icc hsd hmem

/-- Scalar span update map
$\Phi_\beta(\Delta) = \mathbb{E}[W(\Delta, \beta, 1 - q^{(Y)})] -
\mathbb{E}[W(\Delta, \beta, p^{(Y)})]$. -/
noncomputable def smdpSpanMap (p q : ℝ) (ν : PMF ℕ) (β Δ : ℝ) : ℝ :=
  expectedPostDelayVal p q ν (smdpParamVal p q ν Δ β) 1 -
    expectedPostDelayVal p q ν (smdpParamVal p q ν Δ β) 0

/-- Definitional unfolding of `smdpSpanMap`. -/
theorem smdpSpanMap_def (p q : ℝ) (ν : PMF ℕ) (β Δ : ℝ) :
    smdpSpanMap p q ν β Δ =
      expectedPostDelayVal p q ν (smdpParamVal p q ν Δ β) 1 -
        expectedPostDelayVal p q ν (smdpParamVal p q ν Δ β) 0 := by rfl

/-- Contraction estimate for `smdpSpanMap p q ν β` with Lipschitz constant
$1 - 2\,\mathrm{beliefMargin}(p, q) \in [0, 1)$. -/
theorem abs_smdpSpanMap_sub_le {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q))
    (Δ₁ Δ₂ : ℝ) :
    |smdpSpanMap p q ν β Δ₂ - smdpSpanMap p q ν β Δ₁| ≤
      (1 - 2 * beliefMargin p q) * |Δ₂ - Δ₁| := by
  have haux : ∀ d₁ d₂ : ℝ, d₁ ≤ d₂ →
      |smdpSpanMap p q ν β d₂ - smdpSpanMap p q ν β d₁| ≤
        (1 - 2 * beliefMargin p q) * (d₂ - d₁) := fun d₁ d₂ hd ↦ by
    have hs : ∀ s : Fin 2, expectedPostDelayVal p q ν (smdpParamVal p q ν d₂ β) s -
        expectedPostDelayVal p q ν (smdpParamVal p q ν d₁ β) s ∈
          Set.Icc (beliefMargin p q * (d₂ - d₁)) ((1 - beliefMargin p q) * (d₂ - d₁)) := fun s ↦
      expectedPostDelayVal_smdpParamVal_sub_mem_Icc h hν hβ s d₁ d₂ _ _ fun y hy ↦
        smdpParamVal_sub_bounds_of_mem_Icc_margin h hν hβ
          (beliefAtAge_mem_Icc_margin h s (hν.one_le_of_mem_support y hy)) hd
    have h0 := hs 0; have h1 := hs 1
    rw [smdpSpanMap_def, smdpSpanMap_def, abs_le]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  rcases le_total Δ₁ Δ₂ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact haux Δ₁ Δ₂ hle
  · rw [abs_sub_comm, abs_sub_comm Δ₂ Δ₁, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact haux Δ₂ Δ₁ hle

/-- The scalar span operator `smdpSpanMap p q ν β` is a strict contraction on $\mathbb{R}$ with
contraction factor $1 - 2\,\mathrm{beliefMargin}(p, q) < 1$. -/
theorem contractingWith_smdpSpanMap {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    ContractingWith
      ⟨1 - 2 * beliefMargin p q, by linarith [beliefMargin_le_half h]⟩
      (smdpSpanMap p q ν β) := by
  refine ⟨show (1 - 2 * beliefMargin p q : ℝ) < 1 by linarith [beliefMargin_pos h],
    LipschitzWith.of_dist_le_mul fun Δ₁ Δ₂ ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm Δ₁ Δ₂]
  exact abs_smdpSpanMap_sub_le h hν hβ Δ₁ Δ₂

/-- Existence and uniqueness of the fixed point of `smdpSpanMap p q ν β` on $\mathbb{R}$. -/
theorem existsUnique_smdpSpanMap_fixedPoint {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    ∃! Δ : ℝ, smdpSpanMap p q ν β Δ = Δ := by
  have hc := contractingWith_smdpSpanMap h hν hβ
  exact ⟨hc.fixedPoint (smdpSpanMap p q ν β), hc.fixedPoint_isFixedPt,
    fun _ hΔ ↦ hc.fixedPoint_unique hΔ⟩

/-- The unique fixed point $\Delta^*(\beta)$ of `smdpSpanMap p q ν β` (defaulting to $0$ outside
the valid domain). -/
noncomputable def smdpFixedSpan (p q : ℝ) (ν : PMF ℕ) (β : ℝ) : ℝ :=
  @dite _ (∃! Δ : ℝ, smdpSpanMap p q ν β Δ = Δ) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h.exists) (fun _ ↦ 0)

/-- Definitional unfolding of `smdpFixedSpan`. -/
theorem smdpFixedSpan_def (p q : ℝ) (ν : PMF ℕ) (β : ℝ) :
    smdpFixedSpan p q ν β =
      @dite _ (∃! Δ : ℝ, smdpSpanMap p q ν β Δ = Δ) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h.exists) (fun _ ↦ 0) := by rfl

/-- Fixed-point identity for `smdpFixedSpan`. -/
theorem smdpSpanMap_smdpFixedSpan {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    smdpSpanMap p q ν β (smdpFixedSpan p q ν β) = smdpFixedSpan p q ν β := by
  classical
  have hu := existsUnique_smdpSpanMap_fixedPoint h hν hβ
  rw [smdpFixedSpan_def]; simp only [hu, ↓reduceDIte]
  exact Classical.choose_spec hu.exists

/-- Uniqueness characterization of `smdpFixedSpan`: any fixed point of `smdpSpanMap p q ν β` equals
`smdpFixedSpan p q ν β`. -/
theorem smdpFixedSpan_eq_of_fixed {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β Δ : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q))
    (hfix : smdpSpanMap p q ν β Δ = Δ) :
    smdpFixedSpan p q ν β = Δ :=
  (existsUnique_smdpSpanMap_fixedPoint h hν hβ).unique (smdpSpanMap_smdpFixedSpan h hν hβ) hfix

/-! ### 2. Bellman Solutions, Greedy Policy, Variational Gain, and RVI Convergence -/

/-- Average-cost MDP gain $g(\beta) = \mathbb{E}[W(\Delta^*(\beta), \beta, p^{(Y)})]$ associated
with parameter $\beta$. -/
noncomputable def smdpGain (p q : ℝ) (ν : PMF ℕ) (β : ℝ) : ℝ :=
  expectedPostDelayVal p q ν (smdpParamVal p q ν (smdpFixedSpan p q ν β) β) 0

/-- Definitional unfolding of `smdpGain`. -/
theorem smdpGain_def (p q : ℝ) (ν : PMF ℕ) (β : ℝ) :
    smdpGain p q ν β =
      expectedPostDelayVal p q ν (smdpParamVal p q ν (smdpFixedSpan p q ν β) β) 0 := by rfl

/-- Unanchored MDP relative value function
$V_\beta(\omega) = W(\Delta^*(\beta), \beta, \omega) - g(\beta)$. -/
noncomputable def smdpRelVal (p q : ℝ) (ν : PMF ℕ) (β ω : ℝ) : ℝ :=
  smdpParamVal p q ν (smdpFixedSpan p q ν β) β ω - smdpGain p q ν β

/-- Definitional unfolding of `smdpRelVal`. -/
theorem smdpRelVal_def (p q : ℝ) (ν : PMF ℕ) (β ω : ℝ) :
    smdpRelVal p q ν β ω =
      smdpParamVal p q ν (smdpFixedSpan p q ν β) β ω - smdpGain p q ν β := by rfl

/-- Relative value function anchored at the reference belief state $\omega = p$. -/
noncomputable def smdpAnchoredRelVal (p q : ℝ) (ν : PMF ℕ) (β ω : ℝ) : ℝ :=
  anchoredValue (smdpRelVal p q ν β) p ω

/-- Definitional unfolding of `smdpAnchoredRelVal`. -/
theorem smdpAnchoredRelVal_def (p q : ℝ) (ν : PMF ℕ) (β ω : ℝ) :
    smdpAnchoredRelVal p q ν β ω = anchoredValue (smdpRelVal p q ν β) p ω := by rfl

/-- `smdpRelVal p q ν β` is uniformly bounded on $[0, 1]$. -/
theorem smdpRelVal_bdd_on_Icc {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    ∃ M : ℝ, ∀ ω ∈ Set.Icc (0 : ℝ) 1, |smdpRelVal p q ν β ω| ≤ M := by
  obtain ⟨M, hM⟩ := smdpParamVal_bdd_on_Icc h hν hβ (smdpFixedSpan p q ν β)
  refine ⟨M + |smdpGain p q ν β|, fun ω hω ↦ ?_⟩
  rw [smdpRelVal_def]
  linarith [abs_sub (smdpParamVal p q ν (smdpFixedSpan p q ν β) β ω) (smdpGain p q ν β), hM ω hω]

/-- The post-delay expectation of `smdpRelVal p q ν β` from state $0$ vanishes. -/
theorem expectedPostDelayVal_smdpRelVal_zero {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    expectedPostDelayVal p q ν (smdpRelVal p q ν β) 0 = 0 := by
  have hfun : smdpRelVal p q ν β =
      fun ω ↦ smdpParamVal p q ν (smdpFixedSpan p q ν β) β ω - smdpGain p q ν β := by
    ext ω; exact smdpRelVal_def p q ν β ω
  rw [hfun, expectedPostDelayVal_sub_const_of_bdd_Icc h ν
    (smdpParamVal_bdd_on_Icc h hν hβ (smdpFixedSpan p q ν β)), smdpGain_def, sub_self]

/-- The post-delay expectation of `smdpRelVal p q ν β` from state $1$ equals the fixed span
`smdpFixedSpan p q ν β`. -/
theorem expectedPostDelayVal_smdpRelVal_one {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    expectedPostDelayVal p q ν (smdpRelVal p q ν β) 1 = smdpFixedSpan p q ν β := by
  have hfun : smdpRelVal p q ν β =
      fun ω ↦ smdpParamVal p q ν (smdpFixedSpan p q ν β) β ω - smdpGain p q ν β := by
    ext ω; exact smdpRelVal_def p q ν β ω
  rw [hfun, expectedPostDelayVal_sub_const_of_bdd_Icc h ν
    (smdpParamVal_bdd_on_Icc h hν hβ (smdpFixedSpan p q ν β)), smdpGain_def,
    ← smdpSpanMap_def, smdpSpanMap_smdpFixedSpan h hν hβ]

/-- At the fixed span $\Delta^*(\beta)$, the full Bellman action objective of `smdpRelVal` coincides
pointwise with the reduced scalar objective `smdpActionObj`. -/
theorem bellmanActionObj_smdpRelVal_eq {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q))
    (ω : ℝ) (Z : ℕ) :
    bellmanActionObj p q ν (smdpRelVal p q ν β) ω β Z =
      smdpActionObj p q ν (smdpFixedSpan p q ν β) β ω Z := by
  rw [bellmanActionObj_def, smdpActionObj_def,
    expectedRelFutureVal_eq_convex_comb_of_bdd_Icc h ν (smdpRelVal_bdd_on_Icc h hν hβ),
    expectedPostDelayVal_smdpRelVal_zero h hν hβ,
    expectedPostDelayVal_smdpRelVal_one h hν hβ]
  ring

/-- `smdpRelVal p q ν β` and `smdpGain p q ν β` solve the unanchored average-cost MDP Bellman
optimality equation on `reachableBeliefs p q`. -/
theorem satisfiesUnanchoredMDPBellman_smdpRelVal {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) {β : ℝ}
    (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    SatisfiesUnanchoredMDPBellman p q ν β (smdpGain p q ν β) (smdpRelVal p q ν β) := by
  rw [satisfiesUnanchoredMDPBellman_iff]
  intro ω hω
  have hfun : bellmanActionObj p q ν (smdpRelVal p q ν β) ω β =
      smdpActionObj p q ν (smdpFixedSpan p q ν β) β ω := by
    ext Z; exact bellmanActionObj_smdpRelVal_eq h hν hβ ω Z
  rw [hfun, show smdpGain p q ν β + smdpRelVal p q ν β ω =
      smdpParamVal p q ν (smdpFixedSpan p q ν β) β ω by rw [smdpRelVal_def]; ring]
  exact (isLeast_range_smdpActionObj h hν hβ (smdpFixedSpan p q ν β)
    (reachableBeliefs_subset_Icc h hω)).isGLB

/-- `smdpAnchoredRelVal p q ν β` and `smdpGain p q ν β` solve the $p$-anchored RVI system. -/
theorem satisfiesAnchoredRVI_smdpAnchoredRelVal {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) {β : ℝ}
    (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    SatisfiesAnchoredRVI p q ν β (smdpGain p q ν β) (smdpAnchoredRelVal p q ν β) := by
  have hBc : SatisfiesUnanchoredMDPBellman p q ν β (smdpGain p q ν β)
      (clampUnit (smdpRelVal p q ν β)) := by
    rw [satisfiesUnanchoredMDPBellman_iff]
    intro ω hω
    have hfun : bellmanActionObj p q ν (clampUnit (smdpRelVal p q ν β)) ω β =
        bellmanActionObj p q ν (smdpRelVal p q ν β) ω β :=
      funext fun Z ↦ bellmanActionObj_clampUnit h ν _ ω β Z
    rw [hfun, clampUnit_eq_of_mem_Icc _ (reachableBeliefs_subset_Icc h hω)]
    exact (satisfiesUnanchoredMDPBellman_iff ..).mp
      (satisfiesUnanchoredMDPBellman_smdpRelVal h hν hβ) ω hω
  have hRVIc := satisfiesAnchoredRVI_of_satisfiesUnanchoredMDPBellman h.add_ne_zero
    (clampUnit_bdd (smdpRelVal_bdd_on_Icc h hν hβ)) hBc
  have hanch_eq : ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      anchoredValue (clampUnit (smdpRelVal p q ν β)) p ω =
        smdpAnchoredRelVal p q ν β ω := fun ω hω ↦ by
    rw [smdpAnchoredRelVal_def, anchoredValue_def, anchoredValue_def,
      clampUnit_eq_of_mem_Icc _ hω, clampUnit_eq_of_mem_Icc _ ⟨h.p_pos.le, h.p_lt_one.le⟩]
  have hobj_eq : ∀ ω, bellmanActionObj p q ν (smdpAnchoredRelVal p q ν β) ω β =
      bellmanActionObj p q ν (anchoredValue (clampUnit (smdpRelVal p q ν β)) p) ω β := fun ω ↦
    funext fun Z ↦ bellmanActionObj_congr_Icc h ν (fun x hx ↦ (hanch_eq x hx).symm) ω β Z
  exact ⟨fun ω hω ↦ by
      rw [hobj_eq ω, ← hanch_eq ω (reachableBeliefs_subset_Icc h hω)]; exact hRVIc.bellman_glb ω hω,
    by rw [hobj_eq p]; exact hRVIc.anchor_glb⟩

/-- Greedy Bellman-minimizing stationary waiting-time policy choosing the least waiting time
$Z \in \mathbb{N}$ attaining `smdpParamVal p q ν (smdpFixedSpan p q ν β) β ω`. -/
noncomputable def smdpGreedyPolicy (p q : ℝ) (ν : PMF ℕ) (β ω : ℝ) : ℕ :=
  @dite _ (∃ Z : ℕ, smdpActionObj p q ν (smdpFixedSpan p q ν β) β ω Z =
      smdpParamVal p q ν (smdpFixedSpan p q ν β) β ω) (Classical.propDecidable _)
    (fun h ↦ Nat.find h) (fun _ ↦ 0)

/-- Definitional unfolding of `smdpGreedyPolicy`. -/
theorem smdpGreedyPolicy_def (p q : ℝ) (ν : PMF ℕ) (β ω : ℝ) :
    smdpGreedyPolicy p q ν β ω =
      @dite _ (∃ Z : ℕ, smdpActionObj p q ν (smdpFixedSpan p q ν β) β ω Z =
          smdpParamVal p q ν (smdpFixedSpan p q ν β) β ω) (Classical.propDecidable _)
        (fun h ↦ Nat.find h) (fun _ ↦ 0) := by rfl

/-- `smdpGreedyPolicy p q ν β` is uniformly bounded on $[0, 1]$. -/
theorem exists_smdpGreedyPolicy_le {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    ∃ K : ℕ, ∀ ω ∈ Set.Icc (0 : ℝ) 1, smdpGreedyPolicy p q ν β ω ≤ K := by
  classical
  obtain ⟨K, hK⟩ := exists_uniform_smdpParamVal_attained h hν hβ (smdpFixedSpan p q ν β)
  refine ⟨K, fun ω hω ↦ ?_⟩
  obtain ⟨Z, hZK, hZeq, _⟩ := hK ω hω
  have hex : ∃ Z' : ℕ, smdpActionObj p q ν (smdpFixedSpan p q ν β) β ω Z' =
      smdpParamVal p q ν (smdpFixedSpan p q ν β) β ω := ⟨Z, hZeq⟩
  rw [smdpGreedyPolicy_def]; simp only [hex, ↓reduceDIte]
  exact (Nat.find_min' hex hZeq).trans hZK

/-- `smdpGreedyPolicy p q ν β` has finite mean waiting time. -/
theorem isFiniteMeanWait_smdpGreedyPolicy {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    IsFiniteMeanWait p q ν (smdpGreedyPolicy p q ν β) :=
  IsFiniteMeanWait.of_bdd h ν (exists_smdpGreedyPolicy_le h hν hβ)

/-- `smdpGreedyPolicy p q ν β` attains the Bellman optimality equation at every $\omega \in [0, 1]$.
-/
theorem bellmanActionObj_smdpGreedyPolicy_eq {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q))
    {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1) :
    bellmanActionObj p q ν (smdpRelVal p q ν β) ω β (smdpGreedyPolicy p q ν β ω) =
      smdpGain p q ν β + smdpRelVal p q ν β ω := by
  classical
  obtain ⟨Z, hZ⟩ := (isLeast_range_smdpActionObj h hν hβ (smdpFixedSpan p q ν β) hω).1
  have hex : ∃ Z' : ℕ, smdpActionObj p q ν (smdpFixedSpan p q ν β) β ω Z' =
      smdpParamVal p q ν (smdpFixedSpan p q ν β) β ω := ⟨Z, hZ⟩
  rw [bellmanActionObj_smdpRelVal_eq h hν hβ, smdpGreedyPolicy_def]
  simp only [hex, ↓reduceDIte]; rw [Nat.find_spec hex, smdpRelVal_def]; ring

/-- Variational lower bound: `smdpGain p q ν β` bounds the stationary net cost of every finite-mean
stationary waiting-time policy from below. -/
theorem smdpGain_le_policyStationaryNetCost {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q))
    {d : ℝ → ℕ} (hd : IsFiniteMeanWait p q ν d) :
    smdpGain p q ν β ≤
      policyStationaryUoI p q ν d - β * policyStationaryDuration p q ν d := by
  refine policyStationaryNetCost_ge_of_bellman h hν
    (clampUnit_bdd (smdpRelVal_bdd_on_Icc h hν hβ)) hd fun ω hω ↦ ?_
  have hω01 := mem_Icc_zero_one_of_margin h hω
  rw [clampUnit_eq_of_mem_Icc _ hω01, bellmanActionObj_clampUnit h,
    bellmanActionObj_smdpRelVal_eq h hν hβ, smdpRelVal_def, add_sub_cancel]
  exact (isLeast_range_smdpActionObj h hν hβ (smdpFixedSpan p q ν β) hω01).2 ⟨d ω, rfl⟩

/-- Variational attainment: `smdpGreedyPolicy p q ν β` achieves the stationary net cost
`smdpGain p q ν β`. -/
theorem smdpGain_eq_policyStationaryNetCost_greedy {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) {β : ℝ}
    (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    smdpGain p q ν β =
      policyStationaryUoI p q ν (smdpGreedyPolicy p q ν β) -
        β * policyStationaryDuration p q ν (smdpGreedyPolicy p q ν β) := by
  refine policyStationaryNetCost_eq_of_bellman h hν
    (clampUnit_bdd (smdpRelVal_bdd_on_Icc h hν hβ))
    (isFiniteMeanWait_smdpGreedyPolicy h hν hβ) fun ω hω ↦ ?_
  have hω01 := mem_Icc_zero_one_of_margin h hω
  rw [clampUnit_eq_of_mem_Icc _ hω01, bellmanActionObj_clampUnit h]
  exact (bellmanActionObj_smdpGreedyPolicy_eq h hν hβ hω01).symm

/-- Relative value iteration (RVI) gain estimate at anchor state $\omega = p$. -/
noncomputable def rviGainEst (p q : ℝ) (ν : PMF ℕ) (β : ℝ) (V : ℝ → ℝ) : ℝ :=
  ⨅ Z : ℕ, bellmanActionObj p q ν V p β Z

/-- Definitional unfolding of `rviGainEst`. -/
theorem rviGainEst_def (p q : ℝ) (ν : PMF ℕ) (β : ℝ) (V : ℝ → ℝ) :
    rviGainEst p q ν β V = ⨅ Z : ℕ, bellmanActionObj p q ν V p β Z := by rfl

/-- Single relative value iteration (RVI) update anchored at $\omega = p$. -/
noncomputable def rviStep (p q : ℝ) (ν : PMF ℕ) (β : ℝ) (V : ℝ → ℝ) (ω : ℝ) : ℝ :=
  (⨅ Z : ℕ, bellmanActionObj p q ν V ω β Z) - (⨅ Z : ℕ, bellmanActionObj p q ν V p β Z)

/-- Definitional unfolding of `rviStep`. -/
theorem rviStep_def (p q : ℝ) (ν : PMF ℕ) (β : ℝ) (V : ℝ → ℝ) (ω : ℝ) :
    rviStep p q ν β V ω =
      (⨅ Z : ℕ, bellmanActionObj p q ν V ω β Z) - (⨅ Z : ℕ, bellmanActionObj p q ν V p β Z) := by
  rfl

private lemma iInf_bellmanActionObj_eq_of_bdd_Icc {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) {β : ℝ}
    (hβ : β < binaryEntropy (equilibriumBelief p q))
    {V : ℝ → ℝ} (hV : ∃ M, ∀ ω ∈ Set.Icc (0 : ℝ) 1, |V ω| ≤ M)
    {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1) :
    (⨅ Z : ℕ, bellmanActionObj p q ν V ω β Z) =
      smdpParamVal p q ν
        (expectedPostDelayVal p q ν V 1 - expectedPostDelayVal p q ν V 0) β ω +
        expectedPostDelayVal p q ν V 0 := by
  set c₀ := expectedPostDelayVal p q ν V 0
  set Δ := expectedPostDelayVal p q ν V 1 - c₀
  have hfun : bellmanActionObj p q ν V ω β = fun Z ↦ smdpActionObj p q ν Δ β ω Z + c₀ := by
    ext Z
    rw [bellmanActionObj_def, smdpActionObj_def,
      expectedRelFutureVal_eq_convex_comb_of_bdd_Icc h ν hV]
    dsimp [c₀, Δ]; ring
  have hl := isLeast_range_smdpActionObj h hν hβ Δ hω
  have hl' : IsLeast (Set.range (fun Z : ℕ ↦ smdpActionObj p q ν Δ β ω Z + c₀))
      (smdpParamVal p q ν Δ β ω + c₀) :=
    ⟨by obtain ⟨Z, hZ⟩ := hl.1; exact ⟨Z, by simp [hZ]⟩,
      by rintro _ ⟨Z, rfl⟩; linarith [hl.2 ⟨Z, rfl⟩]⟩
  rw [hfun]; exact hl'.csInf_eq

private lemma rviStep_eq_on_Icc {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q))
    {V : ℝ → ℝ} (hV : ∃ M, ∀ ω ∈ Set.Icc (0 : ℝ) 1, |V ω| ≤ M)
    {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1) :
    rviStep p q ν β V ω =
      smdpParamVal p q ν (expectedPostDelayVal p q ν V 1 - expectedPostDelayVal p q ν V 0) β ω -
        smdpParamVal p q ν (expectedPostDelayVal p q ν V 1 -
          expectedPostDelayVal p q ν V 0) β p := by
  rw [rviStep_def, iInf_bellmanActionObj_eq_of_bdd_Icc h hν hβ hV hω,
    iInf_bellmanActionObj_eq_of_bdd_Icc h hν hβ hV ⟨h.p_pos.le, h.p_lt_one.le⟩]
  ring

private lemma rviStep_iterate_bdd_and_span {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q))
    {V₀ : ℝ → ℝ} (hV₀ : ∃ M, ∀ ω ∈ Set.Icc (0 : ℝ) 1, |V₀ ω| ≤ M) (n : ℕ) :
    (∃ M, ∀ ω ∈ Set.Icc (0 : ℝ) 1, |(rviStep p q ν β)^[n] V₀ ω| ≤ M) ∧
      expectedPostDelayVal p q ν ((rviStep p q ν β)^[n] V₀) 1 -
        expectedPostDelayVal p q ν ((rviStep p q ν β)^[n] V₀) 0 =
          (smdpSpanMap p q ν β)^[n]
            (expectedPostDelayVal p q ν V₀ 1 - expectedPostDelayVal p q ν V₀ 0) := by
  induction n with
  | zero => exact ⟨hV₀, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set V := (rviStep p q ν β)^[n] V₀
    set Δ := expectedPostDelayVal p q ν V 1 - expectedPostDelayVal p q ν V 0
    have hbdd := smdpParamVal_bdd_on_Icc h hν hβ Δ
    constructor
    · obtain ⟨M, hM⟩ := hbdd
      refine ⟨M + |smdpParamVal p q ν Δ β p|, fun ω hω ↦ ?_⟩
      rw [rviStep_eq_on_Icc h hν hβ ih.1 hω]
      linarith [abs_sub (smdpParamVal p q ν Δ β ω) (smdpParamVal p q ν Δ β p), hM ω hω]
    · have hcongr : ∀ s : Fin 2, expectedPostDelayVal p q ν (rviStep p q ν β V) s =
          expectedPostDelayVal p q ν (fun ω ↦ smdpParamVal p q ν Δ β ω -
            smdpParamVal p q ν Δ β p) s := fun s ↦
        expectedPostDelayVal_congr_Icc h ν (fun ω hω ↦ rviStep_eq_on_Icc h hν hβ ih.1 hω) s
      rw [hcongr 1, hcongr 0, expectedPostDelayVal_sub_const_of_bdd_Icc h ν hbdd,
        expectedPostDelayVal_sub_const_of_bdd_Icc h ν hbdd, ← ih.2, smdpSpanMap_def]
      ring

/-- The post-delay value span of the $n$-th RVI iterate equals the $n$-th iterate of the scalar
contraction `smdpSpanMap p q ν β` applied to the initial span. -/
theorem rviStep_iterate_span_eq {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q))
    {V₀ : ℝ → ℝ} (hV₀ : ∃ M, ∀ ω ∈ Set.Icc (0 : ℝ) 1, |V₀ ω| ≤ M) (n : ℕ) :
    expectedPostDelayVal p q ν ((rviStep p q ν β)^[n] V₀) 1 -
      expectedPostDelayVal p q ν ((rviStep p q ν β)^[n] V₀) 0 =
        (smdpSpanMap p q ν β)^[n]
          (expectedPostDelayVal p q ν V₀ 1 - expectedPostDelayVal p q ν V₀ 0) :=
  (rviStep_iterate_bdd_and_span h hν hβ hV₀ n).2

private lemma continuous_smdpParamVal_span {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q))
    {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (fun Δ : ℝ ↦ smdpParamVal p q ν Δ β ω) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun Δ₁ Δ₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_comm, abs_sub_comm Δ₁ Δ₂]
    exact abs_smdpParamVal_sub_le h hν hβ hω Δ₁ Δ₂).continuous

private lemma continuous_expectedPostDelayVal_smdpParamVal {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) {β : ℝ}
    (hβ : β < binaryEntropy (equilibriumBelief p q)) (s : Fin 2) :
    Continuous (fun Δ : ℝ ↦ expectedPostDelayVal p q ν (smdpParamVal p q ν Δ β) s) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun Δ₁ Δ₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_le.mpr (expectedPostDelayVal_smdpParamVal_sub_mem_Icc h hν hβ s Δ₂ Δ₁
      (-|Δ₁ - Δ₂|) |Δ₁ - Δ₂| fun y _ ↦ by
        rw [Set.mem_Icc, ← abs_le]
        exact abs_smdpParamVal_sub_le h hν hβ (beliefAtAge_mem_Icc h s y) Δ₂ Δ₁)).continuous

private lemma tendsto_smdpSpanMap_iterate {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q)) (Δ₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ (smdpSpanMap p q ν β)^[n] Δ₀) atTop (𝓝 (smdpFixedSpan p q ν β)) := by
  have hc := contractingWith_smdpSpanMap h hν hβ
  have hfix : hc.fixedPoint (smdpSpanMap p q ν β) = smdpFixedSpan p q ν β :=
    (smdpFixedSpan_eq_of_fixed h hν hβ hc.fixedPoint_isFixedPt).symm
  simpa [hfix] using hc.tendsto_iterate_fixedPoint Δ₀

/-- Constructive RVI gain convergence: starting from any value function bounded on $[0, 1]$, the
anchored RVI gain estimates converge to `smdpGain p q ν β`. -/
theorem tendsto_rviGainEst {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q))
    {V₀ : ℝ → ℝ} (hV₀ : ∃ M, ∀ ω ∈ Set.Icc (0 : ℝ) 1, |V₀ ω| ≤ M) :
    Tendsto (fun n : ℕ ↦ rviGainEst p q ν β ((rviStep p q ν β)^[n] V₀)) atTop
      (𝓝 (smdpGain p q ν β)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  set Δ₀ := expectedPostDelayVal p q ν V₀ 1 - expectedPostDelayVal p q ν V₀ 0
  have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨h.p_pos.le, h.p_lt_one.le⟩
  have hformula : ∀ n : ℕ, rviGainEst p q ν β ((rviStep p q ν β)^[n + 1] V₀) =
      smdpParamVal p q ν ((smdpSpanMap p q ν β)^[n + 1] Δ₀) β p +
        expectedPostDelayVal p q ν (smdpParamVal p q ν ((smdpSpanMap p q ν β)^[n] Δ₀) β) 0 -
        smdpParamVal p q ν ((smdpSpanMap p q ν β)^[n] Δ₀) β p := fun n ↦ by
    have hn := rviStep_iterate_bdd_and_span h hν hβ hV₀ n
    have hn1 := rviStep_iterate_bdd_and_span h hν hβ hV₀ (n + 1)
    have hcongr : expectedPostDelayVal p q ν ((rviStep p q ν β)^[n + 1] V₀) 0 =
        expectedPostDelayVal p q ν
          (fun ω ↦ smdpParamVal p q ν ((smdpSpanMap p q ν β)^[n] Δ₀) β ω -
            smdpParamVal p q ν ((smdpSpanMap p q ν β)^[n] Δ₀) β p) 0 := by
      rw [Function.iterate_succ_apply']
      exact expectedPostDelayVal_congr_Icc h ν
        (fun ω hω ↦ by rw [rviStep_eq_on_Icc h hν hβ hn.1 hω, hn.2]) 0
    rw [rviGainEst_def, iInf_bellmanActionObj_eq_of_bdd_Icc h hν hβ hn1.1 hp01, hn1.2, hcongr,
      expectedPostDelayVal_sub_const_of_bdd_Icc h ν (smdpParamVal_bdd_on_Icc h hν hβ _)]
    ring
  simp_rw [hformula]
  have hΔ := tendsto_smdpSpanMap_iterate h hν hβ Δ₀
  have h1 := ((continuous_smdpParamVal_span h hν hβ hp01).tendsto _).comp
    ((tendsto_add_atTop_iff_nat 1).mpr hΔ)
  have h2 := ((continuous_expectedPostDelayVal_smdpParamVal h hν hβ 0).tendsto _).comp hΔ
  have h3 := ((continuous_smdpParamVal_span h hν hβ hp01).tendsto _).comp hΔ
  simpa [smdpGain_def] using (h1.add h2).sub h3

/-- Constructive RVI value convergence: starting from any value function bounded on $[0, 1]$, the
anchored RVI iterates converge pointwise on $[0, 1]$ to `smdpAnchoredRelVal p q ν β`. -/
theorem tendsto_rviStep_iterate {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q))
    {V₀ : ℝ → ℝ} (hV₀ : ∃ M, ∀ ω ∈ Set.Icc (0 : ℝ) 1, |V₀ ω| ≤ M)
    {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (rviStep p q ν β)^[n] V₀ ω) atTop
      (𝓝 (smdpAnchoredRelVal p q ν β ω)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  set Δ₀ := expectedPostDelayVal p q ν V₀ 1 - expectedPostDelayVal p q ν V₀ 0
  have hformula : ∀ n : ℕ, (rviStep p q ν β)^[n + 1] V₀ ω =
      smdpParamVal p q ν ((smdpSpanMap p q ν β)^[n] Δ₀) β ω -
        smdpParamVal p q ν ((smdpSpanMap p q ν β)^[n] Δ₀) β p := fun n ↦ by
    have hn := rviStep_iterate_bdd_and_span h hν hβ hV₀ n
    rw [Function.iterate_succ_apply', rviStep_eq_on_Icc h hν hβ hn.1 hω, hn.2]
  simp_rw [hformula]
  have hΔ := tendsto_smdpSpanMap_iterate h hν hβ Δ₀
  have h1 := ((continuous_smdpParamVal_span h hν hβ hω).tendsto _).comp hΔ
  have h2 := ((continuous_smdpParamVal_span h hν hβ ⟨h.p_pos.le, h.p_lt_one.le⟩).tendsto _).comp hΔ
  simpa [smdpAnchoredRelVal_def, anchoredValue_def, smdpRelVal_def] using h1.sub h2

/-! ### 3. Dinkelbach Root, Repaired Theorem 1 Global Optimality, and Algorithm 1 (`Bisec-RVI`) -/

private lemma expectedDelay_le_policyStationaryDuration {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) {d : ℝ → ℕ} (hd : IsFiniteMeanWait p q ν d) :
    expectedDelay ν ≤ policyStationaryDuration p q ν d := by
  have hs : ∀ s : Fin 2, expectedDelay ν ≤ policyEpochDurationByState p q ν d s := fun s ↦ by
    rw [policyEpochDurationByState_def,
      show expectedDelay ν = ∑' y : ℕ, (ν y).toReal * expectedDelay ν by
        rw [tsum_mul_right, tsum_pmf_toReal_eq_one, one_mul]]
    exact ((summable_pmf_toReal ν).mul_right (expectedDelay ν)).tsum_le_tsum
      (fun y ↦ mul_le_mul_of_nonneg_left (expectedDelay_le_epochExpectedDuration hν _)
        ENNReal.toReal_nonneg) (summable_policyEpochDurationByState hν hd s)
  rw [policyStationaryDuration_def]
  have h0 := mul_le_mul_of_nonneg_left (hs 0) (policyStationaryProb0_pos h hν d).le
  have h1 := mul_le_mul_of_nonneg_left (hs 1) (policyStationaryProb1_pos h hν d).le
  linarith [show (policyStationaryProb0 p q ν d + policyStationaryProb1 p q ν d) *
      expectedDelay ν = expectedDelay ν by rw [policyStationaryProb0_add_prob1 h hν d, one_mul]]

/-- Quantitative strict decrease of `smdpGain p q ν` on $(-\infty, H(\omega^*))$ with slope bounded
above by $-\mathbb{E}[Y]$. -/
theorem smdpGain_sub_le {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    (hβ₂ : β₂ < binaryEntropy (equilibriumBelief p q)) :
    smdpGain p q ν β₂ - smdpGain p q ν β₁ ≤ -(β₂ - β₁) * expectedDelay ν := by
  have hβ₁ : β₁ < binaryEntropy (equilibriumBelief p q) := lt_of_le_of_lt hβ hβ₂
  have hd₁ := isFiniteMeanWait_smdpGreedyPolicy h hν hβ₁
  nlinarith [smdpGain_eq_policyStationaryNetCost_greedy h hν hβ₁,
    smdpGain_le_policyStationaryNetCost h hν hβ₂ hd₁,
    expectedDelay_le_policyStationaryDuration h hν hd₁]

/-- `smdpGain p q ν` is strictly decreasing on $(-\infty, H(\omega^*))$. -/
theorem smdpGain_strictAntiOn {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    StrictAntiOn (smdpGain p q ν) (Set.Iio (binaryEntropy (equilibriumBelief p q))) :=
  fun _ _ _ hβ₂ hlt ↦ by
    linarith [smdpGain_sub_le h hν hlt.le hβ₂, mul_pos (sub_pos.mpr hlt) hν.expectedDelay_pos]

/-- `smdpGain p q ν` is concave on $(-\infty, H(\omega^*))$. -/
theorem concaveOn_smdpGain {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    ConcaveOn ℝ (Set.Iio (binaryEntropy (equilibriumBelief p q))) (smdpGain p q ν) := by
  refine ⟨convex_Iio _, fun β₁ hβ₁ β₂ hβ₂ a b ha hb hab ↦ ?_⟩
  have hcomb : a * β₁ + b * β₂ < binaryEntropy (equilibriumBelief p q) := by
    have := (convex_Iio (binaryEntropy (equilibriumBelief p q))) hβ₁ hβ₂ ha hb hab
    simpa [smul_eq_mul] using this
  set d := smdpGreedyPolicy p q ν (a * β₁ + b * β₂)
  have hd := isFiniteMeanWait_smdpGreedyPolicy h hν hcomb
  have h0 := smdpGain_eq_policyStationaryNetCost_greedy h hν hcomb
  have h1 := smdpGain_le_policyStationaryNetCost h hν hβ₁ hd
  have h2 := smdpGain_le_policyStationaryNetCost h hν hβ₂ hd
  simp only [smul_eq_mul]
  have hid : policyStationaryUoI p q ν d - (a * β₁ + b * β₂) * policyStationaryDuration p q ν d =
      a * (policyStationaryUoI p q ν d - β₁ * policyStationaryDuration p q ν d) +
        b * (policyStationaryUoI p q ν d - β₂ * policyStationaryDuration p q ν d) := by
    have hu : policyStationaryUoI p q ν d = (a + b) * policyStationaryUoI p q ν d := by
      rw [hab, one_mul]
    linarith [show (a + b) * policyStationaryUoI p q ν d -
        (a * β₁ + b * β₂) * policyStationaryDuration p q ν d =
        a * (policyStationaryUoI p q ν d - β₁ * policyStationaryDuration p q ν d) +
          b * (policyStationaryUoI p q ν d - β₂ * policyStationaryDuration p q ν d) by ring]
  nlinarith

/-- `smdpGain p q ν` is continuous on $(-\infty, H(\omega^*))$. -/
theorem continuousOn_smdpGain {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    ContinuousOn (smdpGain p q ν) (Set.Iio (binaryEntropy (equilibriumBelief p q))) :=
  (concaveOn_smdpGain h hν).continuousOn isOpen_Iio

/-- At $\beta = 0$, the SMDP gain is strictly positive: $g(0) > 0$. -/
theorem smdpGain_zero_pos {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    0 < smdpGain p q ν 0 := by
  have h0_lt : (0 : ℝ) < binaryEntropy (equilibriumBelief p q) :=
    binaryEntropy_pos h.equilibriumBelief_pos h.equilibriumBelief_lt_one
  set d := smdpGreedyPolicy p q ν 0
  have hd := isFiniteMeanWait_smdpGreedyPolicy h hν h0_lt
  rw [smdpGain_eq_policyStationaryNetCost_greedy h hν h0_lt, zero_mul, sub_zero,
    policyStationaryUoI_def]
  have hnonneg : 0 ≤ policyEpochCostByState p q ν d 1 := by
    rw [policyEpochCostByState_def]
    exact tsum_nonneg fun y ↦ mul_nonneg ENNReal.toReal_nonneg
      (epochExpectedUoI_nonneg h ν (beliefAtAge_mem_Icc h 1 y) _)
  obtain ⟨y₀, hy₀⟩ := ν.support_nonempty
  have hy₀_ge := hν.one_le_of_mem_support y₀ hy₀
  have hcost0_pos : 0 < policyEpochCostByState p q ν d 0 := by
    rw [policyEpochCostByState_def]
    refine lt_of_lt_of_le (mul_pos (pmf_toReal_pos_of_mem_support hy₀) ?_)
      ((summable_policyEpochCostByState h hν hd 0).le_tsum y₀ fun y _ ↦
        mul_nonneg ENNReal.toReal_nonneg
          (epochExpectedUoI_nonneg h ν (beliefAtAge_mem_Icc h 0 y) _))
    rw [epochExpectedUoI_def]
    refine lt_of_lt_of_le (mul_pos (pmf_toReal_pos_of_mem_support hy₀) ?_)
      ((summable_epochExpectedUoI h hν (beliefAtAge_mem_Icc h 0 y₀) _).le_tsum y₀ fun y _ ↦
        mul_nonneg ENNReal.toReal_nonneg
          (epochCumEntropy_nonneg h (beliefAtAge_mem_Icc h 0 y₀) _))
    rw [epochCumEntropy_def]
    have hsingle := Finset.single_le_sum
      (f := fun k ↦ binaryEntropy (beliefEvol p q k (beliefAtAge p q 0 y₀)))
      (fun k _ ↦ binaryEntropy_nonneg
        (beliefEvol_mem_Icc h.p_pos h.p_lt_one h.q_pos h.q_lt_one
          (beliefAtAge_mem_Icc h 0 y₀) k).1
        (beliefEvol_mem_Icc h.p_pos h.p_lt_one h.q_pos h.q_lt_one
          (beliefAtAge_mem_Icc h 0 y₀) k).2)
      (Finset.mem_range.mpr (by omega : 0 < d (beliefAtAge p q 0 y₀) + y₀))
    rw [beliefEvol_zero h.add_ne_zero] at hsingle
    have hm := beliefAtAge_mem_Icc_margin h 0 hy₀_ge
    exact lt_of_lt_of_le (binaryEntropy_pos ((beliefMargin_pos h).trans_le hm.1)
      (hm.2.trans_lt (by linarith [beliefMargin_pos h]))) hsingle
  nlinarith [policyStationaryProb0_pos h hν d, (policyStationaryProb1_pos h hν d).le]

/-- At the zero-wait average UoI $\bar{p}_{\mathrm{zw}}$, the SMDP gain is nonpositive:
$g(\bar{p}_{\mathrm{zw}}) \le 0$. -/
theorem smdpGain_zeroWaitAvg_nonpos {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    smdpGain p q ν (zeroWaitStationaryAvgUoI p q ν) ≤ 0 := by
  have hzw_fin : IsFiniteMeanWait p q ν (fun _ ↦ 0) :=
    IsFiniteMeanWait.of_bdd h ν ⟨0, fun _ _ ↦ le_rfl⟩
  have hle := smdpGain_le_policyStationaryNetCost h hν
    (zeroWaitStationaryAvgUoI_lt_equilibriumEntropy h hν) hzw_fin
  have havg := policyLongRunAvgUoI_zeroWait h hν
  rw [policyLongRunAvgUoI_def] at havg
  have heq : policyStationaryUoI p q ν (fun _ ↦ 0) -
      zeroWaitStationaryAvgUoI p q ν * policyStationaryDuration p q ν (fun _ ↦ 0) = 0 := by
    rw [← havg, div_mul_cancel₀ _ (policyStationaryDuration_pos h hν hzw_fin).ne', sub_self]
  linarith

/-- Existence and uniqueness of the Dinkelbach root of `smdpGain p q ν` on $(-\infty, H(\omega^*))$.
-/
theorem existsUnique_smdpGain_eq_zero {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    ∃! β : ℝ, β ∈ Set.Iio (binaryEntropy (equilibriumBelief p q)) ∧ smdpGain p q ν β = 0 := by
  set βzw := zeroWaitStationaryAvgUoI p q ν
  have hsub : Set.Icc (0 : ℝ) βzw ⊆ Set.Iio (binaryEntropy (equilibriumBelief p q)) :=
    fun _ hx ↦ lt_of_le_of_lt hx.2 (zeroWaitStationaryAvgUoI_lt_equilibriumEntropy h hν)
  obtain ⟨βstar, hβstar_mem, hβstar_eq⟩ := intermediate_value_Icc'
    (zeroWaitStationaryAvgUoI_pos h hν).le ((continuousOn_smdpGain h hν).mono hsub)
    ⟨smdpGain_zeroWaitAvg_nonpos h hν, (smdpGain_zero_pos h hν).le⟩
  exact ⟨βstar, ⟨hsub hβstar_mem, hβstar_eq⟩, fun _ hβ' ↦
    (smdpGain_strictAntiOn h hν).injOn hβ'.1 (hsub hβstar_mem) (hβ'.2.trans hβstar_eq.symm)⟩

/-- The optimal long-run average UoI $\bar{p}_{\mathrm{opt}}$ defined as the unique Dinkelbach root
of `smdpGain p q ν` in $(-\infty, H(\omega^*))$. -/
noncomputable def smdpOptAvgUoI (p q : ℝ) (ν : PMF ℕ) : ℝ :=
  @dite _ (∃! β : ℝ, β ∈ Set.Iio (binaryEntropy (equilibriumBelief p q)) ∧ smdpGain p q ν β = 0)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h.exists) (fun _ ↦ 0)

/-- Definitional unfolding of `smdpOptAvgUoI`. -/
theorem smdpOptAvgUoI_def (p q : ℝ) (ν : PMF ℕ) :
    smdpOptAvgUoI p q ν =
      @dite _ (∃! β : ℝ, β ∈ Set.Iio (binaryEntropy (equilibriumBelief p q)) ∧
          smdpGain p q ν β = 0)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h.exists) (fun _ ↦ 0) := by rfl

/-- Strict entropy gap $\bar{p}_{\mathrm{opt}} < H(\omega^*)$. -/
theorem smdpOptAvgUoI_lt_equilibriumEntropy {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    smdpOptAvgUoI p q ν < binaryEntropy (equilibriumBelief p q) := by
  classical
  have hu := existsUnique_smdpGain_eq_zero h hν
  rw [smdpOptAvgUoI_def]; simp only [hu, ↓reduceDIte]
  exact (Classical.choose_spec hu.exists).1

/-- Root identity `smdpGain p q ν (smdpOptAvgUoI p q ν) = 0`. -/
theorem smdpGain_smdpOptAvgUoI {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    smdpGain p q ν (smdpOptAvgUoI p q ν) = 0 := by
  classical
  have hu := existsUnique_smdpGain_eq_zero h hν
  rw [smdpOptAvgUoI_def]; simp only [hu, ↓reduceDIte]
  exact (Classical.choose_spec hu.exists).2

/-- Uniqueness characterization of `smdpOptAvgUoI`: any root of `smdpGain p q ν` below $H(\omega^*)$
equals `smdpOptAvgUoI p q ν`. -/
theorem smdpOptAvgUoI_eq_of_smdpGain_eq_zero {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q))
    (h0 : smdpGain p q ν β = 0) :
    smdpOptAvgUoI p q ν = β :=
  (existsUnique_smdpGain_eq_zero h hν).unique
    ⟨smdpOptAvgUoI_lt_equilibriumEntropy h hν, smdpGain_smdpOptAvgUoI h hν⟩ ⟨hβ, h0⟩

/-- Dinkelbach strict upper equivalence: $\bar{p}_{\mathrm{opt}} < \beta \iff g(\beta) < 0$. -/
theorem smdpDinkelbach_lt_iff {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    smdpOptAvgUoI p q ν < β ↔ smdpGain p q ν β < 0 := by
  have hopt := smdpOptAvgUoI_lt_equilibriumEntropy h hν
  refine ⟨fun hlt ↦ by simpa [smdpGain_smdpOptAvgUoI h hν] using
      smdpGain_strictAntiOn h hν hopt hβ hlt, fun hneg ↦ ?_⟩
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [smdpGain_smdpOptAvgUoI h hν] at hneg; exact lt_irrefl 0 hneg
  · have := smdpGain_strictAntiOn h hν hβ hopt hlt
    rw [smdpGain_smdpOptAvgUoI h hν] at this; linarith

/-- Dinkelbach weak upper equivalence: $\bar{p}_{\mathrm{opt}} \le \beta \iff g(\beta) \le 0$. -/
theorem smdpDinkelbach_le_iff {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    smdpOptAvgUoI p q ν ≤ β ↔ smdpGain p q ν β ≤ 0 := by
  refine ⟨fun hle ↦ ?_, fun hnonpos ↦ ?_⟩
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [smdpGain_smdpOptAvgUoI h hν]
    · exact ((smdpDinkelbach_lt_iff h hν hβ).mp hlt).le
  · by_contra hlt; push Not at hlt
    have := smdpGain_strictAntiOn h hν hβ (smdpOptAvgUoI_lt_equilibriumEntropy h hν) hlt
    rw [smdpGain_smdpOptAvgUoI h hν] at this; linarith

/-- Dinkelbach strict lower equivalence: $\beta < \bar{p}_{\mathrm{opt}} \iff 0 < g(\beta)$. -/
theorem smdpDinkelbach_gt_iff {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    β < smdpOptAvgUoI p q ν ↔ 0 < smdpGain p q ν β := by
  rw [← not_le, ← not_le, smdpDinkelbach_le_iff h hν hβ]

/-- Dinkelbach weak lower equivalence: $\beta \le \bar{p}_{\mathrm{opt}} \iff 0 \le g(\beta)$. -/
theorem smdpDinkelbach_ge_iff {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    β ≤ smdpOptAvgUoI p q ν ↔ 0 ≤ smdpGain p q ν β := by
  rw [← not_lt, ← not_lt, smdpDinkelbach_lt_iff h hν hβ]

/-- Dinkelbach root equivalence: $g(\beta) = 0 \iff \beta = \bar{p}_{\mathrm{opt}}$. -/
theorem smdpDinkelbach_eq_zero_iff {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {β : ℝ} (hβ : β < binaryEntropy (equilibriumBelief p q)) :
    smdpGain p q ν β = 0 ↔ β = smdpOptAvgUoI p q ν :=
  ⟨fun h0 ↦ (smdpOptAvgUoI_eq_of_smdpGain_eq_zero h hν hβ h0).symm,
    fun hEq ↦ hEq ▸ smdpGain_smdpOptAvgUoI h hν⟩

/-- Strict positivity $0 < \bar{p}_{\mathrm{opt}}$. -/
theorem smdpOptAvgUoI_pos {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    0 < smdpOptAvgUoI p q ν :=
  (smdpDinkelbach_gt_iff h hν (binaryEntropy_pos h.equilibriumBelief_pos
    h.equilibriumBelief_lt_one)).mpr (smdpGain_zero_pos h hν)

/-- The optimal average UoI does not exceed the zero-wait average UoI. -/
theorem smdpOptAvgUoI_le_zeroWaitStationaryAvgUoI {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) :
    smdpOptAvgUoI p q ν ≤ zeroWaitStationaryAvgUoI p q ν :=
  (smdpDinkelbach_le_iff h hν (zeroWaitStationaryAvgUoI_lt_equilibriumEntropy h hν)).mpr
    (smdpGain_zeroWaitAvg_nonpos h hν)

/-- Repaired SMDP Bellman and anchored RVI optimality theorem: at $\beta = \bar{p}_{\mathrm{opt}}$,
`smdpAnchoredRelVal p q ν (smdpOptAvgUoI p q ν)` simultaneously satisfies `SatisfiesSMDPBellman`
and zero-gain `SatisfiesAnchoredRVI`. -/
theorem theorem1_repaired_bellman {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    SatisfiesSMDPBellman p q ν (smdpOptAvgUoI p q ν)
        (smdpAnchoredRelVal p q ν (smdpOptAvgUoI p q ν)) ∧
      SatisfiesAnchoredRVI p q ν (smdpOptAvgUoI p q ν) 0
        (smdpAnchoredRelVal p q ν (smdpOptAvgUoI p q ν)) := by
  have hRVI := satisfiesAnchoredRVI_smdpAnchoredRelVal h hν
    (smdpOptAvgUoI_lt_equilibriumEntropy h hν)
  rw [smdpGain_smdpOptAvgUoI h hν] at hRVI
  exact ⟨((theorem1_smdp_iff_anchoredRVI h.add_ne_zero ν _ _).mpr hRVI).1, hRVI⟩

/-- Optimal stationary waiting-time policy obtained by greedily minimizing the repaired SMDP Bellman
equation at $\beta = \bar{p}_{\mathrm{opt}}$. -/
noncomputable def smdpOptPolicy (p q : ℝ) (ν : PMF ℕ) : ℝ → ℕ :=
  smdpGreedyPolicy p q ν (smdpOptAvgUoI p q ν)

/-- Definitional unfolding of `smdpOptPolicy`. -/
theorem smdpOptPolicy_def (p q : ℝ) (ν : PMF ℕ) :
    smdpOptPolicy p q ν = smdpGreedyPolicy p q ν (smdpOptAvgUoI p q ν) := by rfl

/-- Repaired global optimality theorem: `smdpOptPolicy p q ν` has finite mean waiting time,
achieves long-run average UoI equal to `smdpOptAvgUoI p q ν` from every initial distribution
$\mu_1 \in [0, 1]$, and attains the global lower bound across all non-stationary finite-mean
sampling strategies $\sigma$. -/
theorem theorem1_repaired_global_optimality {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    IsFiniteMeanWait p q ν (smdpOptPolicy p q ν) ∧
    policyLongRunAvgUoI p q ν (smdpOptPolicy p q ν) = smdpOptAvgUoI p q ν ∧
    (∀ μ₁ ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (strategyAvgUoI p q ν (fun _ ↦ smdpOptPolicy p q ν) μ₁) atTop
        (𝓝 (smdpOptAvgUoI p q ν))) ∧
    (∀ (σ : ℕ → ℝ → ℕ), (∀ i, IsFiniteMeanWait p q ν (σ i)) →
      ∀ μ₁ ∈ Set.Icc (0 : ℝ) 1,
        smdpOptAvgUoI p q ν ≤ Filter.liminf (strategyAvgUoI p q ν σ μ₁) atTop) := by
  have hopt_lt := smdpOptAvgUoI_lt_equilibriumEntropy h hν
  have hfin : IsFiniteMeanWait p q ν (smdpOptPolicy p q ν) := by
    rw [smdpOptPolicy_def]; exact isFiniteMeanWait_smdpGreedyPolicy h hν hopt_lt
  have havg : policyLongRunAvgUoI p q ν (smdpOptPolicy p q ν) = smdpOptAvgUoI p q ν := by
    have hnet := smdpGain_eq_policyStationaryNetCost_greedy h hν hopt_lt
    rw [smdpGain_smdpOptAvgUoI h hν, ← smdpOptPolicy_def] at hnet
    rw [policyLongRunAvgUoI_def, div_eq_iff (policyStationaryDuration_pos h hν hfin).ne']
    linarith
  refine ⟨hfin, havg, fun μ₁ _hμ₁ ↦ by
      simpa [havg] using tendsto_strategyAvgUoI_stationary h hν hfin μ₁,
    fun σ hσ μ₁ hμ₁ ↦ ?_⟩
  refine liminf_strategyAvgUoI_ge_of_bellman h hν
    (clampUnit_bdd (smdpRelVal_bdd_on_Icc h hν hopt_lt))
    (fun ω hω Z ↦ ?_) hσ hμ₁
  have hω01 := mem_Icc_zero_one_of_margin h hω
  rw [clampUnit_eq_of_mem_Icc _ hω01, bellmanActionObj_clampUnit h,
    bellmanActionObj_smdpRelVal_eq h hν hopt_lt, smdpRelVal_def, smdpGain_smdpOptAvgUoI h hν,
    sub_zero]
  exact (isLeast_range_smdpActionObj h hν hopt_lt (smdpFixedSpan p q ν _) hω01).2 ⟨Z, rfl⟩

/-- Outer bisection objective of `Bisec-RVI`: evaluates `smdpGain p q ν β` for $\beta < H(\omega^*)$
and returns $-1$ for $\beta \ge H(\omega^*)$. -/
noncomputable def smdpBisecObj (p q : ℝ) (ν : PMF ℕ) (β : ℝ) : ℝ :=
  if β < binaryEntropy (equilibriumBelief p q) then smdpGain p q ν β else -1

/-- Definitional unfolding of `smdpBisecObj`. -/
theorem smdpBisecObj_def (p q : ℝ) (ν : PMF ℕ) (β : ℝ) :
    smdpBisecObj p q ν β =
      if β < binaryEntropy (equilibriumBelief p q) then smdpGain p q ν β else -1 := by rfl

private lemma smdpBisecObj_sign_bounds {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    0 ≤ smdpOptAvgUoI p q ν ∧
    smdpOptAvgUoI p q ν ≤ 1 ∧
    (∀ β, 0 < smdpBisecObj p q ν β → β ≤ smdpOptAvgUoI p q ν) ∧
    (∀ β, smdpBisecObj p q ν β ≤ 0 → smdpOptAvgUoI p q ν ≤ β) := by
  have hopt_lt := smdpOptAvgUoI_lt_equilibriumEntropy h hν
  refine ⟨(smdpOptAvgUoI_pos h hν).le,
    hopt_lt.le.trans (binaryEntropy_le_one h.equilibriumBelief_pos.le
      h.equilibriumBelief_lt_one.le),
    fun β hpos ↦ ?_, fun β hnonpos ↦ ?_⟩
  · rw [smdpBisecObj_def] at hpos
    split_ifs at hpos with hβ
    · exact ((smdpDinkelbach_gt_iff h hν hβ).mpr hpos).le
    · linarith
  · rw [smdpBisecObj_def] at hnonpos
    split_ifs at hnonpos with hβ
    · exact (smdpDinkelbach_le_iff h hν hβ).mpr hnonpos
    · push Not at hβ; exact hopt_lt.le.trans hβ

/-- Quantitative geometric convergence rate $(1 / 2)^{n + 1}$ of the `Bisec-RVI` outer bisection
iterates to `smdpOptAvgUoI p q ν`. -/
theorem abs_bisecApprox_sub_smdpOptAvgUoI_le {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) (n : ℕ) :
    |bisecApprox (smdpBisecObj p q ν) n - smdpOptAvgUoI p q ν| ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  obtain ⟨h0, h1, hp, hn⟩ := smdpBisecObj_sign_bounds h hν
  exact abs_bisecApprox_sub_le_of_sign h0 h1 hp hn n

/-- Convergence of the `Bisec-RVI` outer bisection sequence to `smdpOptAvgUoI p q ν`. -/
theorem tendsto_bisecApprox_smdpOptAvgUoI {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    Tendsto (bisecApprox (smdpBisecObj p q ν)) atTop (𝓝 (smdpOptAvgUoI p q ν)) := by
  obtain ⟨h0, h1, hp, hn⟩ := smdpBisecObj_sign_bounds h hν
  exact tendsto_bisecApprox_of_sign h0 h1 hp hn

/-! ### 4. Exact Unit-Delay Optimality on Fig. 3 Parameters and Non-Vacuity Witness -/

private lemma log_le_of_le_pow {u r : ℝ} (hu : 0 < u) (hr : 0 < r) (m : ℕ) (h : u ≤ r ^ m) :
    Real.log u ≤ (m : ℝ) * (r - 1) :=
  (Real.log_le_log hu h).trans <| by
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr) (Nat.cast_nonneg m)

private lemma log_ge_of_pow_le {u r : ℝ} (hr : 0 < r) (m : ℕ) (h : r ^ m ≤ u) :
    (m : ℝ) * (1 - r⁻¹) ≤ Real.log u :=
  (mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hr) (Nat.cast_nonneg m)).trans <| by
    rw [← Real.log_pow]; exact Real.log_le_log (pow_pos hr m) h

private lemma binEntropy_eq_mul_log_inv (x : ℝ) :
    Real.binEntropy x = x * Real.log x⁻¹ + (1 - x) * Real.log (1 - x)⁻¹ := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
    Real.log_inv, Real.log_inv]; ring

private lemma log_five_fourths_bounds :
    2222 / 10000 ≤ Real.log (5 / 4) ∧ Real.log (5 / 4) ≤ 2254 / 10000 :=
  ⟨by linarith [show (2222 / 10000 : ℝ) ≤ 32 * (1 - (144 / 143 : ℝ)⁻¹) by norm_num,
      log_ge_of_pow_le (u := 5 / 4) (r := 144 / 143) (by norm_num) 32 (by norm_num)],
   by linarith [show (32 : ℝ) * (143 / 142 - 1) ≤ 2254 / 10000 by norm_num,
      log_le_of_le_pow (u := 5 / 4) (r := 143 / 142) (by norm_num) (by norm_num) 32 (by norm_num)]⟩

private lemma binaryEntropy_fig3_bounds :
    (880 / 1000 ≤ binaryEntropy (7 / 10) ∧ binaryEntropy (7 / 10) ≤ 890 / 1000) ∧
    (280 / 1000 ≤ binaryEntropy (1 / 20) ∧ binaryEntropy (1 / 20) ≤ 300 / 1000) ∧
    720 / 1000 ≤ binaryEntropy (1 / 5) := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨h54lo, h54hi⟩ := log_five_fourths_bounds
  refine ⟨?_, ?_, ?_⟩
  · rw [binaryEntropy_def, binEntropy_eq_mul_log_inv, show (7 / 10 : ℝ)⁻¹ = 10 / 7 by norm_num,
      show (1 - (7 / 10 : ℝ))⁻¹ = 2 * (5 / 3) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have h10lo : 3560 / 10000 ≤ Real.log (10 / 7) := by
      linarith [show (3560 / 10000 : ℝ) ≤ 256 * (1 - (719 / 718 : ℝ)⁻¹) by norm_num,
        log_ge_of_pow_le (u := 10 / 7) (r := 719 / 718) (by norm_num) 256 (by norm_num)]
    have h10hi : Real.log (10 / 7) ≤ 3596 / 10000 := by
      linarith [show (32 : ℝ) * (90 / 89 - 1) ≤ 3596 / 10000 by norm_num,
        log_le_of_le_pow (u := 10 / 7) (r := 90 / 89) (by norm_num) (by norm_num) 32 (by norm_num)]
    have h5lo : 5099 / 10000 ≤ Real.log (5 / 3) := by
      linarith [show (5099 / 10000 : ℝ) ≤ 256 * (1 - (502 / 501 : ℝ)⁻¹) by norm_num,
        log_ge_of_pow_le (u := 5 / 3) (r := 502 / 501) (by norm_num) 256 (by norm_num)]
    have h5hi : Real.log (5 / 3) ≤ 5162 / 10000 := by
      linarith [show (32 : ℝ) * (63 / 62 - 1) ≤ 5162 / 10000 by norm_num,
        log_le_of_le_pow (u := 5 / 3) (r := 63 / 62) (by norm_num) (by norm_num) 32 (by norm_num)]
    exact ⟨by rw [le_div_iff₀ hlog2]; nlinarith, by rw [div_le_iff₀ hlog2]; nlinarith⟩
  · rw [binaryEntropy_def, binEntropy_eq_mul_log_inv,
      show (1 / 20 : ℝ)⁻¹ = 2 ^ 4 * (5 / 4) by norm_num,
      show (1 - (1 / 20 : ℝ))⁻¹ = 20 / 19 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    have h20lo : 512 / 10000 ≤ Real.log (20 / 19) := by
      linarith [show (512 / 10000 : ℝ) ≤ 32 * (1 - (625 / 624 : ℝ)⁻¹) by norm_num,
        log_ge_of_pow_le (u := 20 / 19) (r := 625 / 624) (by norm_num) 32 (by norm_num)]
    have h20hi : Real.log (20 / 19) ≤ 514 / 10000 := by
      linarith [show (32 : ℝ) * (624 / 623 - 1) ≤ 514 / 10000 by norm_num,
        log_le_of_le_pow (u := 20 / 19) (r := 624 / 623) (by norm_num) (by norm_num) 32
          (by norm_num)]
    exact ⟨by rw [le_div_iff₀ hlog2]; nlinarith, by rw [div_le_iff₀ hlog2]; nlinarith⟩
  · rw [binaryEntropy_def, binEntropy_eq_mul_log_inv,
      show (1 / 5 : ℝ)⁻¹ = 2 ^ 2 * (5 / 4) by norm_num,
      show (1 - (1 / 5 : ℝ))⁻¹ = 5 / 4 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, le_div_iff₀ hlog2]
    nlinarith

private lemma binaryEntropy_ge_of_mem_Icc_symm {a x : ℝ} (ha0 : 0 ≤ a) (ha : a < 1 / 2)
    (hx : x ∈ Set.Icc a (1 - a)) : binaryEntropy a ≤ binaryEntropy x := by
  have hd : 0 < 1 - 2 * a := by linarith
  have hwsum : (1 - a - x) / (1 - 2 * a) + (x - a) / (1 - 2 * a) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hd.ne']; ring
  have hxcomb : (1 - a - x) / (1 - 2 * a) * a + (x - a) / (1 - 2 * a) * (1 - a) = x := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']; ring
  simpa only [smul_eq_mul, binaryEntropy_one_sub, hxcomb, ← add_mul, hwsum, one_mul] using
    strictConcaveOn_binaryEntropy.concaveOn.2 (x := a) (y := 1 - a)
      ⟨ha0, by linarith⟩ ⟨by linarith, by linarith⟩
      (div_nonneg (by linarith [hx.2]) hd.le) (div_nonneg (by linarith [hx.1]) hd.le) hwsum

private lemma diracDelayPMF_one_tsum (f : ℕ → ℝ) :
    (∑' y : ℕ, (diracDelayPMF 1 y).toReal * f y) = f 1 := by
  rw [diracDelayPMF_def,
    show (fun y : ℕ ↦ (PMF.pure 1 y).toReal * f y) = fun y : ℕ ↦ if y = 1 then f 1 else 0 by
      ext y; by_cases hy : y = 1 <;> simp [hy],
    tsum_ite_eq]

private lemma beliefEvol_fig3_sub_bound {ω : ℝ} {m k : ℕ} (hk : m ≤ k) :
    |beliefEvol (7 / 10) (19 / 20) k ω - 14 / 33| ≤ |ω - 14 / 33| * (13 / 20) ^ m := by
  have hsub := beliefEvol_sub_equilibriumBelief (p := 7 / 10) (q := 19 / 20) (by norm_num) k ω
  rw [show equilibriumBelief (7 / 10) (19 / 20) = 14 / 33 by rw [equilibriumBelief_def]; norm_num,
    show (1 - (7 / 10 : ℝ) - 19 / 20) = -13 / 20 by norm_num] at hsub
  calc |beliefEvol (7 / 10) (19 / 20) k ω - 14 / 33|
      = |ω - 14 / 33| * (13 / 20 : ℝ) ^ k := by
          rw [hsub, abs_mul, abs_pow, abs_div, abs_neg]; norm_num
    _ ≤ |ω - 14 / 33| * (13 / 20 : ℝ) ^ m := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (abs_nonneg _)

private lemma stageCost_fig3_unit_eq (ω β : ℝ) (Z : ℕ) :
    stageCost (7 / 10) (19 / 20) (diracDelayPMF 1) ω Z β =
      (binaryEntropy ω - β) +
        ∑ j ∈ Finset.range Z, (binaryEntropy (beliefEvol (7 / 10) (19 / 20) (j + 1) ω) - β) := by
  rw [stageCost_def, diracDelayPMF_one_tsum, Finset.sum_range_succ',
    beliefEvol_zero (by norm_num)]; ring

private lemma pOpt_fig3_unit_le : pOpt_fig3_unit ≤ 640 / 1000 := by
  obtain ⟨⟨_, h7hi⟩, ⟨_, h1hi⟩, _⟩ := binaryEntropy_fig3_bounds
  rw [pOpt_fig3_unit_def, show (1 - 19 / 20 : ℝ) = 1 / 20 by norm_num, div_le_iff₀ (by norm_num)]
  linarith

private lemma fig3_unit_zero_min_seven_tenths :
    let Δ := -(20 / 33 : ℝ) * (binaryEntropy (7 / 10) - binaryEntropy (1 / 20))
    ∀ Z : ℕ,
      smdpActionObj (7 / 10) (19 / 20) (diracDelayPMF 1) Δ pOpt_fig3_unit (7 / 10) 0 ≤
        smdpActionObj (7 / 10) (19 / 20) (diracDelayPMF 1) Δ pOpt_fig3_unit (7 / 10) Z := by
  intro Δ Z
  obtain ⟨⟨h7lo, _⟩, ⟨_, h1hi⟩, h15⟩ := binaryEntropy_fig3_bounds
  have hpOpt_le := pOpt_fig3_unit_le
  rw [smdpActionObj_def, smdpActionObj_def, stageCost_fig3_unit_eq, stageCost_fig3_unit_eq,
    Finset.sum_range_zero, add_zero, beliefEvol_zero (by norm_num)]
  have hbe_le : beliefEvol (7 / 10) (19 / 20) Z (7 / 10) ≤ 7 / 10 := match Z with
    | 0 => by rw [beliefEvol_zero (by norm_num)]
    | 1 => by rw [beliefEvol_def]; norm_num
    | k + 2 => by
      have hb := beliefEvol_fig3_sub_bound (ω := 7 / 10) (m := 2) (k := k + 2) (by omega)
      norm_num at hb; linarith [(abs_le.mp hb).2]
  have hsum : 0 ≤ ∑ j ∈ Finset.range Z,
      (binaryEntropy (beliefEvol (7 / 10) (19 / 20) (j + 1) (7 / 10)) - pOpt_fig3_unit) :=
    Finset.sum_nonneg fun j _ ↦ by
      have hmem : beliefEvol (7 / 10) (19 / 20) (j + 1) (7 / 10) ∈
          Set.Icc (1 / 5) (1 - 1 / 5) := match j with
        | 0 => by rw [beliefEvol_def]; constructor <;> norm_num
        | j + 1 => by
          have hb := beliefEvol_fig3_sub_bound (ω := 7 / 10) (m := 2) (k := j + 2) (by omega)
          norm_num at hb; rw [abs_le] at hb; constructor <;> linarith
      linarith [h15.trans (binaryEntropy_ge_of_mem_Icc_symm (by norm_num) (by norm_num) hmem)]
  linarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hbe_le) (show Δ ≤
    0 by dsimp [Δ]; linarith)]

private lemma fig3_unit_zero_min_one_twentieth :
    let Δ := -(20 / 33 : ℝ) * (binaryEntropy (7 / 10) - binaryEntropy (1 / 20))
    ∀ Z : ℕ,
      smdpActionObj (7 / 10) (19 / 20) (diracDelayPMF 1) Δ pOpt_fig3_unit (1 / 20) 0 ≤
        smdpActionObj (7 / 10) (19 / 20) (diracDelayPMF 1) Δ pOpt_fig3_unit (1 / 20) Z := by
  intro Δ Z
  obtain ⟨⟨h7lo, h7hi⟩, ⟨h1lo, _⟩, h15⟩ := binaryEntropy_fig3_bounds
  have hpOpt_le := pOpt_fig3_unit_le
  have hΔ_ge : -(370 / 1000 : ℝ) ≤ Δ := by dsimp [Δ]; linarith
  have hb1 : beliefEvol (7 / 10) (19 / 20) 1 (1 / 20) = 267 / 400 := by
    rw [beliefEvol_def]; norm_num
  have hH1 : 880 / 1000 ≤ binaryEntropy (267 / 400) := by
    have hsym := binaryEntropy_ge_of_mem_Icc_symm (a := 3 / 10) (by norm_num) (by norm_num)
      (x := 267 / 400) ⟨by norm_num, by norm_num⟩
    rw [show (3 / 10 : ℝ) = 1 - 7 / 10 by norm_num, binaryEntropy_one_sub] at hsym; linarith
  rw [smdpActionObj_def, smdpActionObj_def, stageCost_fig3_unit_eq, stageCost_fig3_unit_eq,
    Finset.sum_range_zero, add_zero, beliefEvol_zero (by norm_num)]
  match Z with
  | 0 => simp [beliefEvol_zero (by norm_num : (7 / 10 : ℝ) + 19 / 20 ≠ 0)]
  | 1 => rw [Finset.sum_range_one, zero_add, hb1]; nlinarith
  | Z + 2 =>
    have hbZ := beliefEvol_fig3_sub_bound (ω := 1 / 20) (m := 2) (k := Z + 2) (by omega)
    norm_num at hbZ; rw [abs_le] at hbZ
    have hΔterm : -(370 / 1000 : ℝ) * (584 / 1000 - 1 / 20) ≤
        (beliefEvol (7 / 10) (19 / 20) (Z + 2) (1 / 20) - 1 / 20) * Δ := by
      have h2 := mul_le_mul_of_nonneg_right hΔ_ge
        (show 0 ≤ beliefEvol (7 / 10) (19 / 20) (Z + 2) (1 / 20) - 1 / 20 by linarith)
      nlinarith
    have hsum_ge : binaryEntropy (267 / 400) - pOpt_fig3_unit ≤
        ∑ j ∈ Finset.range (Z + 2),
          (binaryEntropy (beliefEvol (7 / 10) (19 / 20) (j + 1) (1 / 20)) - pOpt_fig3_unit) := by
      rw [Finset.sum_range_succ', zero_add, hb1]
      have hrest : 0 ≤ ∑ j ∈ Finset.range (Z + 1),
          (binaryEntropy (beliefEvol (7 / 10) (19 / 20) (j + 2) (1 / 20)) - pOpt_fig3_unit) :=
        Finset.sum_nonneg fun j _ ↦ by
          have hbj := beliefEvol_fig3_sub_bound (ω := 1 / 20) (m := 2) (k := j + 2) (by omega)
          norm_num at hbj; rw [abs_le] at hbj
          linarith [h15.trans (binaryEntropy_ge_of_mem_Icc_symm
            (a := 1 / 5) (x := beliefEvol (7 / 10) (19 / 20) (j + 2) (1 / 20))
            (by norm_num) (by norm_num) ⟨by linarith, by linarith⟩)]
      linarith
    linarith

/-- On the source parameters $p = 7 / 10$, $q = 19 / 20$ with deterministic unit delay
$\nu = \delta_1$, the repaired optimal average UoI equals `pOpt_fig3_unit` (attained by the
zero-wait policy $Z \equiv 0$). -/
theorem smdpOptAvgUoI_fig3_unit :
    smdpOptAvgUoI (7 / 10) (19 / 20) (diracDelayPMF 1) = pOpt_fig3_unit := by
  have hsrc : IsValidMarkovSource (7 / 10) (19 / 20) := by
    convert isValidMarkovSource_fig3 using 1 <;> norm_num
  have hν : IsValidDelayPMF (diracDelayPMF 1) := isValidDelayPMF_diracDelayPMF le_rfl
  have hpOpt_lt : pOpt_fig3_unit < binaryEntropy (equilibriumBelief (7 / 10) (19 / 20)) := by
    have heq : pOpt_fig3_unit =
        zeroWaitStationaryAvgUoI (7 / 10) (19 / 20) (diracDelayPMF 1) := by
      rw [pOpt_fig3_unit_def, zeroWaitStationaryAvgUoI_def, expectedDelay_diracDelayPMF,
        Nat.cast_one, div_one, zeroWaitStationaryUoI_def, stationaryPostDelayExpect_def,
        diracDelayPMF_one_tsum, pStep_one (by norm_num), qStep_one (by norm_num),
        equilibriumBelief_def, epochExpectedUoI_def, epochExpectedUoI_def, diracDelayPMF_one_tsum,
        diracDelayPMF_one_tsum, zero_add, epochCumEntropy_def, epochCumEntropy_def,
        Finset.sum_range_one, Finset.sum_range_one, beliefEvol_zero (by norm_num),
        beliefEvol_zero (by norm_num)]; ring
    rw [heq]; exact zeroWaitStationaryAvgUoI_lt_equilibriumEntropy hsrc hν
  set Δ : ℝ := -(20 / 33 : ℝ) * (binaryEntropy (7 / 10) - binaryEntropy (1 / 20))
  have hval : ∀ ω, (∀ Z, smdpActionObj (7 / 10) (19 / 20) (diracDelayPMF 1) Δ pOpt_fig3_unit ω 0 ≤
      smdpActionObj (7 / 10) (19 / 20) (diracDelayPMF 1) Δ pOpt_fig3_unit ω Z) →
      smdpParamVal (7 / 10) (19 / 20) (diracDelayPMF 1) Δ pOpt_fig3_unit ω =
        binaryEntropy ω - pOpt_fig3_unit + ω * Δ := fun ω hmin ↦ by
    have hl : IsLeast
        (Set.range (smdpActionObj (7 / 10) (19 / 20) (diracDelayPMF 1) Δ pOpt_fig3_unit ω))
        (smdpActionObj (7 / 10) (19 / 20) (diracDelayPMF 1) Δ pOpt_fig3_unit ω 0) :=
      ⟨⟨0, rfl⟩, by rintro _ ⟨Z, rfl⟩; exact hmin Z⟩
    rw [smdpParamVal_def, iInf, hl.csInf_eq, smdpActionObj_def, stageCost_fig3_unit_eq,
      Finset.sum_range_zero, add_zero, beliefEvol_zero (by norm_num)]
  have he0 : expectedPostDelayVal (7 / 10) (19 / 20) (diracDelayPMF 1)
      (smdpParamVal (7 / 10) (19 / 20) (diracDelayPMF 1) Δ pOpt_fig3_unit) 0 = 0 := by
    rw [expectedPostDelayVal_zero, diracDelayPMF_one_tsum, pStep_one (by norm_num),
      hval _ fig3_unit_zero_min_seven_tenths, pOpt_fig3_unit_def]
    dsimp [Δ]; rw [show (1 - 19 / 20 : ℝ) = 1 / 20 by norm_num]; ring
  have he1 : expectedPostDelayVal (7 / 10) (19 / 20) (diracDelayPMF 1)
      (smdpParamVal (7 / 10) (19 / 20) (diracDelayPMF 1) Δ pOpt_fig3_unit) 1 = Δ := by
    rw [expectedPostDelayVal_one, diracDelayPMF_one_tsum, qStep_one (by norm_num),
      show (1 - 19 / 20 : ℝ) = 1 / 20 by norm_num, hval _ fig3_unit_zero_min_one_twentieth,
      pOpt_fig3_unit_def]
    dsimp [Δ]; rw [show (1 - 19 / 20 : ℝ) = 1 / 20 by norm_num]; ring
  have hΔ_eq : smdpFixedSpan (7 / 10) (19 / 20) (diracDelayPMF 1) pOpt_fig3_unit = Δ :=
    smdpFixedSpan_eq_of_fixed hsrc hν hpOpt_lt (by rw [smdpSpanMap_def, he1, he0, sub_zero])
  exact smdpOptAvgUoI_eq_of_smdpGain_eq_zero hsrc hν hpOpt_lt (by rw [smdpGain_def, hΔ_eq, he0])

/-- Concrete non-vacuity witness: on the Markov source $p = 5 / 100$, $q = 20 / 100$ and two-point
random delay mixture $\nu = (4 / 5)\delta_1 + (1 / 5)\delta_2$, all standing hypotheses hold and
the repaired Bellman, global optimality, and `Bisec-RVI` convergence conclusions are jointly
satisfied. -/
theorem theorem1_repaired_nonvacuous_fig1_twoPoint :
    IsValidMarkovSource (5 / 100) (20 / 100) ∧
    IsValidDelayPMF (twoPointDelayPMF 2) ∧
    0 < smdpOptAvgUoI (5 / 100) (20 / 100) (twoPointDelayPMF 2) ∧
    SatisfiesSMDPBellman (5 / 100) (20 / 100) (twoPointDelayPMF 2)
      (smdpOptAvgUoI (5 / 100) (20 / 100) (twoPointDelayPMF 2))
      (smdpAnchoredRelVal (5 / 100) (20 / 100) (twoPointDelayPMF 2)
        (smdpOptAvgUoI (5 / 100) (20 / 100) (twoPointDelayPMF 2))) ∧
    policyLongRunAvgUoI (5 / 100) (20 / 100) (twoPointDelayPMF 2)
      (smdpOptPolicy (5 / 100) (20 / 100) (twoPointDelayPMF 2)) =
        smdpOptAvgUoI (5 / 100) (20 / 100) (twoPointDelayPMF 2) ∧
    Tendsto (bisecApprox (smdpBisecObj (5 / 100) (20 / 100) (twoPointDelayPMF 2))) atTop
      (𝓝 (smdpOptAvgUoI (5 / 100) (20 / 100) (twoPointDelayPMF 2))) := by
  have hsrc := isValidMarkovSource_fig1
  have hν : IsValidDelayPMF (twoPointDelayPMF 2) := isValidDelayPMF_twoPointDelayPMF (by omega)
  exact ⟨hsrc, hν, smdpOptAvgUoI_pos hsrc hν, (theorem1_repaired_bellman hsrc hν).1,
    (theorem1_repaired_global_optimality hsrc hν).2.1,
    tendsto_bisecApprox_smdpOptAvgUoI hsrc hν⟩

end Papers.arxiv_2405_02924
