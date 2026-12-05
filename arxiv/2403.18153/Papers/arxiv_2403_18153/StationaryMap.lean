/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Aldous, Madelyn Cruz, Shi Feng,
   "Markov chains and mappings of distributions on compact spaces II: Numerics and Conjectures",
   arXiv:2403.18153, https://arxiv.org/abs/2403.18153. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.PseudoMinorization
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2403_18153.Kernel

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Stationary Distribution Mapping $\pi_{j,k}$

Constructs the stationary distribution map `nearestStationary θ j k` ($\pi_{j,k}$) for the
$j$-th nearest sample Markov kernel `nearestKernel θ j k` on a separable Borel pseudometric space
`S`, and establishes geometric convergence in total variation distance and mutual absolute
continuity with $\theta$.

## Main declarations

* `Papers.arxiv_2403_18153.pow_add_one_sub_pow_ge`: convexity lower bound
  $p^k + (1 - p)^k \ge 2^{-(k - 1)}$ for $p \in [0, 1]$ and $k \ge 1$.
* `Papers.arxiv_2403_18153.nearestKernel_apply_le_add`,
  `Papers.arxiv_2403_18153.etvDist_nearestKernel_le`,
  `Papers.arxiv_2403_18153.nearestMinorizationMeasure`,
  `Papers.arxiv_2403_18153.isPseudoMinorized_nearestKernel`,
  `Papers.arxiv_2403_18153.existsUnique_invariant_nearestKernel`: pairwise pseudo-minorization of
  `nearestKernel θ j k` with parameter $2^{-(k - 1)}$ and unique invariant probability measure.
* `Papers.arxiv_2403_18153.nearestStationary`,
  `Papers.arxiv_2403_18153.nearestStationary_invariant`,
  `Papers.arxiv_2403_18153.eq_nearestStationary_of_invariant`: the stationary distribution map
  $\pi_{j,k}(\theta)$ and its characterization.
* `Papers.arxiv_2403_18153.tvDist_div_two_pow_comp_nearestStationary_le`,
  `Papers.arxiv_2403_18153.tvDist_div_two_dirac_pow_comp_nearestStationary_le`,
  `Papers.arxiv_2403_18153.tendsto_tvDist_pow_comp_nearestStationary`,
  `Papers.arxiv_2403_18153.tendsto_tvDist_pow_comp_dirac_nearestStationary`: geometric
  variation-distance mixing bounds $D(2t) \le (1 - k^{-(k - 1)})^t$.
* `Papers.arxiv_2403_18153.pow_apply_le_nearestStationary`,
  `Papers.arxiv_2403_18153.nearestStationary_le_mul`,
  `Papers.arxiv_2403_18153.nearestStationary_absolutelyContinuous`,
  `Papers.arxiv_2403_18153.absolutelyContinuous_nearestStationary`,
  `Papers.arxiv_2403_18153.support_nearestStationary`: universal bounds
  $\theta(A)^k \le \pi(A) \le k \theta(A)$, mutual absolute continuity, and equality of supports.

## Source correspondence

* `mappings_long.tex` (`arXiv:2403.18153`), Section 2
  (`\label{sec:2}`, lines 273–294): Theorem `\ref{T:1}` (`mappings_short` Theorem 1), eqs.
  `\ref{VD}` and `\ref{tkA}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2403_18153

section ElementaryBounds

/-- For `p ∈ [0, 1]` and `k ≥ 1`, `p ^ k + (1 - p) ^ k ≥ 1 / 2 ^ (k - 1)`. -/
theorem pow_add_one_sub_pow_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / 2 ^ (k - 1) ≤ p ^ k + (1 - p) ^ k := by
  have hconv := (convexOn_pow k).2 (Set.mem_Ici.mpr hp0)
    (Set.mem_Ici.mpr (sub_nonneg.mpr hp1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) * p + (1 / 2 : ℝ) * (1 - p) = 1 / 2 := by ring
  simp only [smul_eq_mul, hmid] at hconv
  have hpow : (1 : ℝ) / 2 ^ (k - 1) = 2 * ((1 / 2 : ℝ) ^ k) := by
    calc
      (1 : ℝ) / 2 ^ (k - 1) = 2 * ((1 / 2 : ℝ) ^ (k - 1) * (1 / 2)) := by
        rw [one_div_pow]
        ring
      _ = 2 * ((1 / 2 : ℝ) ^ k) := by rw [← pow_succ, Nat.sub_add_cancel hk]
  linarith

end ElementaryBounds

section StationaryMap

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S]
  [SecondCountableTopology S]

/-- Eventwise row difference bound for `nearestKernel θ j k` when `1 ≤ j ≤ k` and `2 ≤ k`. -/
theorem nearestKernel_apply_le_add (θ : ProbabilityMeasure S) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k) {A : Set S} (hA : MeasurableSet A) (x y : S) :
    nearestKernel θ j k x A ≤
      nearestKernel θ j k y A + ENNReal.ofReal (1 - 1 / (2 : ℝ) ^ (k - 1)) := by
  have hk1 : 1 ≤ k := Nat.one_le_of_lt hk
  let p : ℝ := (θ : Measure S).real A
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := by
    simp [p]
  have hx_compl : ((θ : Measure S) Aᶜ) ^ k ≤ nearestKernel θ j k x Aᶜ :=
    pow_apply_le_nearestKernel hj1 hjk x hA.compl
  have hy_mem : ((θ : Measure S) A) ^ k ≤ nearestKernel θ j k y A :=
    pow_apply_le_nearestKernel hj1 hjk y hA
  have hx_real : (1 - p) ^ k ≤ 1 - (nearestKernel θ j k x).real A := by
    have htr := ENNReal.toReal_mono (measure_ne_top (nearestKernel θ j k x) Aᶜ) hx_compl
    rw [ENNReal.toReal_pow, ← measureReal_def, ← measureReal_def] at htr
    have hθc : (θ : Measure S).real Aᶜ = 1 - p := by
      have hsum := probReal_add_probReal_compl (μ := (θ : Measure S)) hA
      linarith
    have hkc : (nearestKernel θ j k x).real Aᶜ = 1 - (nearestKernel θ j k x).real A := by
      have hsum := probReal_add_probReal_compl (μ := nearestKernel θ j k x) hA
      linarith
    rw [hθc, hkc] at htr
    exact htr
  have hy_real : p ^ k ≤ (nearestKernel θ j k y).real A := by
    have htr := ENNReal.toReal_mono (measure_ne_top (nearestKernel θ j k y) A) hy_mem
    rwa [ENNReal.toReal_pow, ← measureReal_def, ← measureReal_def] at htr
  have hpow := pow_add_one_sub_pow_ge hp0 hp1 hk1
  have hreal : (nearestKernel θ j k x).real A ≤
      (nearestKernel θ j k y).real A + (1 - 1 / (2 : ℝ) ^ (k - 1)) := by linarith
  have hnonneg : 0 ≤ 1 - 1 / (2 : ℝ) ^ (k - 1) := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
    have hdiv : 1 / (2 : ℝ) ^ (k - 1) ≤ 1 := div_le_one_of_le₀ h2 (by positivity)
    linarith
  have hof := ENNReal.ofReal_le_ofReal hreal
  rwa [ENNReal.ofReal_add measureReal_nonneg hnonneg, ofReal_measureReal,
    ofReal_measureReal] at hof

/-- Rowwise extended total-variation bound for `nearestKernel θ j k`. -/
theorem etvDist_nearestKernel_le (θ : ProbabilityMeasure S) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k) (x y : S) :
    etvDist (nearestKernel θ j k x) (nearestKernel θ j k y) ≤
      2 * ENNReal.ofReal (1 - 1 / (2 : ℝ) ^ (k - 1)) :=
  (etvDist_le_two_mul_iff (by simp)).mpr fun _ hA ↦
    nearestKernel_apply_le_add θ hj1 hjk hk hA x y

/-- Pairwise overlap lower bound `(nearestKernel θ j k x ⊓ nearestKernel θ j k y) univ` ≥
`2^(-(k-1))`. -/
theorem ofReal_le_inf_nearestKernel_univ (θ : ProbabilityMeasure S) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k) (x y : S) :
    ENNReal.ofReal (1 / (2 : ℝ) ^ (k - 1)) ≤
      (nearestKernel θ j k x ⊓ nearestKernel θ j k y) univ := by
  have hetv := etvDist_nearestKernel_le θ hj1 hjk hk x y
  rw [etvDist_eq_two_mul_univ_sub_inf_univ (by simp), measure_univ] at hetv
  rw [ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top] at hetv
  have hε0 : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ (k - 1) := by positivity
  have hε1 : (1 : ℝ) / (2 : ℝ) ^ (k - 1) ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  rw [ENNReal.ofReal_sub 1 hε0, ENNReal.ofReal_one] at hetv
  have ha1 : (nearestKernel θ j k x ⊓ nearestKernel θ j k y) univ ≤ 1 :=
    (Measure.measure_mono_left inf_le_left univ).trans_eq measure_univ
  have hb1 : ENNReal.ofReal (1 / (2 : ℝ) ^ (k - 1)) ≤ 1 := by
    simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hε1
  calc
    ENNReal.ofReal (1 / (2 : ℝ) ^ (k - 1)) =
        1 - (1 - ENNReal.ofReal (1 / (2 : ℝ) ^ (k - 1))) :=
      (ENNReal.sub_sub_cancel ENNReal.one_ne_top hb1).symm
    _ ≤ 1 - (1 - (nearestKernel θ j k x ⊓ nearestKernel θ j k y) univ) :=
      tsub_le_tsub_left hetv 1
    _ = (nearestKernel θ j k x ⊓ nearestKernel θ j k y) univ :=
      ENNReal.sub_sub_cancel ENNReal.one_ne_top ha1

/-- Normalized pairwise minorization measure for `nearestKernel θ j k`. -/
def nearestMinorizationMeasure (θ : ProbabilityMeasure S) (j k : ℕ) (x y : S) : Measure S :=
  ((nearestKernel θ j k x ⊓ nearestKernel θ j k y) univ)⁻¹ •
    (nearestKernel θ j k x ⊓ nearestKernel θ j k y)

/-- Definitional unfolding of `nearestMinorizationMeasure`. -/
theorem nearestMinorizationMeasure_def (θ : ProbabilityMeasure S) (j k : ℕ) (x y : S) :
    nearestMinorizationMeasure θ j k x y =
      ((nearestKernel θ j k x ⊓ nearestKernel θ j k y) univ)⁻¹ •
        (nearestKernel θ j k x ⊓ nearestKernel θ j k y) := rfl

/-- `nearestKernel θ j k` satisfies global pairwise pseudo-minorization with weight
`1 / 2 ^ (k - 1)`. -/
theorem isPseudoMinorized_nearestKernel (θ : ProbabilityMeasure S) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k) :
    IsPseudoMinorized (nearestKernel θ j k) (1 / (2 : ℝ) ^ (k - 1))
      (nearestMinorizationMeasure θ j k) := by
  have hε0 : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ (k - 1) := by positivity
  refine isPseudoMinorized_iff.mpr ⟨hε0, fun x y ↦ ?_, fun x y B _ ↦ ?_⟩
  · refine ⟨?_⟩
    have hinf : ENNReal.ofReal (1 / (2 : ℝ) ^ (k - 1)) ≤
        (nearestKernel θ j k x ⊓ nearestKernel θ j k y) univ :=
      ofReal_le_inf_nearestKernel_univ θ hj1 hjk hk x y
    have hpos : 0 < (nearestKernel θ j k x ⊓ nearestKernel θ j k y) univ :=
      (ENNReal.ofReal_pos.mpr (by positivity)).trans_le hinf
    have hlt : (nearestKernel θ j k x ⊓ nearestKernel θ j k y) univ < ∞ :=
      (Measure.measure_mono_left inf_le_left univ).trans_lt (measure_lt_top _ univ)
    rw [nearestMinorizationMeasure_def, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos.ne' hlt.ne
  · have hinf : ENNReal.ofReal (1 / (2 : ℝ) ^ (k - 1)) ≤
        (nearestKernel θ j k x ⊓ nearestKernel θ j k y) univ :=
      ofReal_le_inf_nearestKernel_univ θ hj1 hjk hk x y
    have hpos : 0 < (nearestKernel θ j k x ⊓ nearestKernel θ j k y) univ :=
      (ENNReal.ofReal_pos.mpr (by positivity)).trans_le hinf
    have hlt : (nearestKernel θ j k x ⊓ nearestKernel θ j k y) univ < ∞ :=
      (Measure.measure_mono_left inf_le_left univ).trans_lt (measure_lt_top _ univ)
    have hcoef : ENNReal.ofReal (1 / (2 : ℝ) ^ (k - 1)) *
        ((nearestKernel θ j k x ⊓ nearestKernel θ j k y) univ)⁻¹ ≤ 1 := by
      calc
        ENNReal.ofReal (1 / (2 : ℝ) ^ (k - 1)) *
            ((nearestKernel θ j k x ⊓ nearestKernel θ j k y) univ)⁻¹
          ≤ (nearestKernel θ j k x ⊓ nearestKernel θ j k y) univ *
              ((nearestKernel θ j k x ⊓ nearestKernel θ j k y) univ)⁻¹ := by gcongr
        _ = 1 := ENNReal.mul_inv_cancel hpos.ne' hlt.ne
    have hbase : ENNReal.ofReal (1 / (2 : ℝ) ^ (k - 1)) * nearestMinorizationMeasure θ j k x y B ≤
        (nearestKernel θ j k x ⊓ nearestKernel θ j k y) B := by
      rw [nearestMinorizationMeasure_def, smul_apply, smul_eq_mul, ← mul_assoc]
      calc
        (ENNReal.ofReal (1 / (2 : ℝ) ^ (k - 1)) *
            ((nearestKernel θ j k x ⊓ nearestKernel θ j k y) univ)⁻¹) *
            (nearestKernel θ j k x ⊓ nearestKernel θ j k y) B
          ≤ 1 * (nearestKernel θ j k x ⊓ nearestKernel θ j k y) B := by gcongr
        _ = (nearestKernel θ j k x ⊓ nearestKernel θ j k y) B := one_mul _
    exact ⟨hbase.trans (Measure.measure_mono_left inf_le_left B),
      hbase.trans (Measure.measure_mono_left inf_le_right B)⟩

/-- Existence and uniqueness of an invariant probability measure for `nearestKernel θ j k` when
`1 ≤ j ≤ k` and `2 ≤ k`. -/
theorem existsUnique_invariant_nearestKernel (θ : ProbabilityMeasure S) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k) :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ (nearestKernel θ j k).Invariant π := by
  have hne : Nonempty S := nonempty_of_isProbabilityMeasure (θ : Measure S)
  have hpm : IsPseudoMinorized (nearestKernel θ j k ^ 1) (1 / (2 : ℝ) ^ (k - 1))
      (nearestMinorizationMeasure θ j k) := by
    simpa only [pow_one] using isPseudoMinorized_nearestKernel θ hj1 hjk hk
  exact hpm.existsUnique_invariant_pow Nat.one_pos (by positivity)

/-- The stationary distribution map sending `θ : ProbabilityMeasure S` to the unique invariant
probability measure of `nearestKernel θ j k` when `1 ≤ j ≤ k` and `2 ≤ k` (and `θ` otherwise). -/
def nearestStationary (θ : ProbabilityMeasure S) (j k : ℕ) : ProbabilityMeasure S :=
  if h : 1 ≤ j ∧ j ≤ k ∧ 2 ≤ k then
    ⟨(existsUnique_invariant_nearestKernel θ h.1 h.2.1 h.2.2).exists.choose,
      (existsUnique_invariant_nearestKernel θ h.1 h.2.1 h.2.2).exists.choose_spec.1⟩
  else θ

/-- Definitional unfolding of `nearestStationary`. -/
theorem nearestStationary_def (θ : ProbabilityMeasure S) (j k : ℕ) :
    nearestStationary θ j k =
      if h : 1 ≤ j ∧ j ≤ k ∧ 2 ≤ k then
        ⟨(existsUnique_invariant_nearestKernel θ h.1 h.2.1 h.2.2).exists.choose,
          (existsUnique_invariant_nearestKernel θ h.1 h.2.1 h.2.2).exists.choose_spec.1⟩
      else θ := rfl

/-- Outside `1 ≤ j ∧ j ≤ k ∧ 2 ≤ k`, `nearestStationary θ j k` defaults to `θ`. -/
theorem nearestStationary_of_not (θ : ProbabilityMeasure S) {j k : ℕ}
    (h : ¬(1 ≤ j ∧ j ≤ k ∧ 2 ≤ k)) :
    nearestStationary θ j k = θ :=
  dite_eq_right h

/-- `nearestStationary θ j k` is invariant for `nearestKernel θ j k` when `1 ≤ j ≤ k` and `2 ≤ k`.
-/
theorem nearestStationary_invariant (θ : ProbabilityMeasure S) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k) :
    (nearestKernel θ j k).Invariant (nearestStationary θ j k : Measure S) := by
  have h : 1 ≤ j ∧ j ≤ k ∧ 2 ≤ k := ⟨hj1, hjk, hk⟩
  have heq : nearestStationary θ j k =
      ⟨(existsUnique_invariant_nearestKernel θ h.1 h.2.1 h.2.2).exists.choose,
        (existsUnique_invariant_nearestKernel θ h.1 h.2.1 h.2.2).exists.choose_spec.1⟩ :=
    dite_eq_left h
  rw [heq, ProbabilityMeasure.coe_mk]
  exact (existsUnique_invariant_nearestKernel θ h.1 h.2.1 h.2.2).exists.choose_spec.2

/-- Any probability measure invariant under `nearestKernel θ j k` equals `nearestStationary θ j k`
when `1 ≤ j ≤ k` and `2 ≤ k`. -/
theorem eq_nearestStationary_of_invariant (θ : ProbabilityMeasure S) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k) {π : ProbabilityMeasure S}
    (hπ : (nearestKernel θ j k).Invariant (π : Measure S)) :
    π = nearestStationary θ j k := by
  have h : 1 ≤ j ∧ j ≤ k ∧ 2 ≤ k := ⟨hj1, hjk, hk⟩
  have heq : nearestStationary θ j k =
      ⟨(existsUnique_invariant_nearestKernel θ h.1 h.2.1 h.2.2).exists.choose,
        (existsUnique_invariant_nearestKernel θ h.1 h.2.1 h.2.2).exists.choose_spec.1⟩ :=
    dite_eq_left h
  apply ProbabilityMeasure.toMeasure_injective
  rw [heq, ProbabilityMeasure.coe_mk]
  exact (existsUnique_invariant_nearestKernel θ h.1 h.2.1 h.2.2).unique ⟨π.prop, hπ⟩
    (existsUnique_invariant_nearestKernel θ h.1 h.2.1 h.2.2).exists.choose_spec

/-- Geometric variation-distance convergence bound for `nearestKernel θ j k` from an arbitrary
initial probability measure `μ`. -/
theorem tvDist_div_two_pow_comp_nearestStationary_le (θ : ProbabilityMeasure S) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k) (μ : ProbabilityMeasure S) (t : ℕ) :
    tvDist ((nearestKernel θ j k ^ t : Kernel S S) ∘ₘ (μ : Measure S))
        (nearestStationary θ j k : Measure S) / 2 ≤
      (1 - 1 / (2 : ℝ) ^ (k - 1)) ^ t := by
  have hpm : IsPseudoMinorized (nearestKernel θ j k ^ 1) (1 / (2 : ℝ) ^ (k - 1))
      (nearestMinorizationMeasure θ j k) := by
    simpa only [pow_one] using isPseudoMinorized_nearestKernel θ hj1 hjk hk
  simpa only [Nat.div_one] using
    hpm.tvDist_div_two_pow_comp_invariant_le_of_pow (nearestStationary_invariant θ hj1 hjk hk) t

/-- Even-time variation-distance bound $D(2t) \le (1 - k^{-(k - 1)})^t$ from an arbitrary starting
point `s : S`. -/
theorem tvDist_div_two_dirac_pow_comp_nearestStationary_le (θ : ProbabilityMeasure S) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k) (s : S) (t : ℕ) :
    tvDist ((nearestKernel θ j k ^ (2 * t) : Kernel S S) ∘ₘ Measure.dirac s)
        (nearestStationary θ j k : Measure S) / 2 ≤
      (1 - 1 / (k : ℝ) ^ (k - 1)) ^ t := by
  let μ : ProbabilityMeasure S := ⟨Measure.dirac s, Measure.dirac.isProbabilityMeasure⟩
  have h1 := tvDist_div_two_pow_comp_nearestStationary_le θ hj1 hjk hk μ (2 * t)
  change tvDist ((nearestKernel θ j k ^ (2 * t) : Kernel S S) ∘ₘ Measure.dirac s)
      (nearestStationary θ j k : Measure S) / 2 ≤ _ at h1
  have hr0 : 0 ≤ 1 - 1 / (2 : ℝ) ^ (k - 1) := by
    have hdiv : 1 / (2 : ℝ) ^ (k - 1) ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    linarith
  have hr1 : 1 - 1 / (2 : ℝ) ^ (k - 1) ≤ 1 := by
    have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (k - 1) := by positivity
    linarith
  have h2t : (1 - 1 / (2 : ℝ) ^ (k - 1)) ^ (2 * t) ≤ (1 - 1 / (2 : ℝ) ^ (k - 1)) ^ t :=
    pow_le_pow_of_le_one hr0 hr1 (by omega : t ≤ 2 * t)
  have h2k : (2 : ℝ) ^ (k - 1) ≤ (k : ℝ) ^ (k - 1) := by
    gcongr
    exact_mod_cast hk
  have hdiv_le : 1 / (k : ℝ) ^ (k - 1) ≤ 1 / (2 : ℝ) ^ (k - 1) :=
    one_div_le_one_div_of_le (by positivity) h2k
  have hbase : 1 - 1 / (2 : ℝ) ^ (k - 1) ≤ 1 - 1 / (k : ℝ) ^ (k - 1) := by linarith
  exact h1.trans (h2t.trans (pow_le_pow_left₀ hr0 hbase t))

/-- Total-variation convergence to stationarity from any initial distribution `μ`. -/
theorem tendsto_tvDist_pow_comp_nearestStationary (θ : ProbabilityMeasure S) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k) (μ : ProbabilityMeasure S) :
    Tendsto
      (fun t : ℕ ↦ tvDist ((nearestKernel θ j k ^ t : Kernel S S) ∘ₘ (μ : Measure S))
        (nearestStationary θ j k : Measure S) / 2)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun t ↦ div_nonneg tvDist_nonneg zero_le_two)
    (fun t ↦ tvDist_div_two_pow_comp_nearestStationary_le θ hj1 hjk hk μ t) ?_
  have hr0 : 0 ≤ 1 - 1 / (2 : ℝ) ^ (k - 1) := by
    have hdiv : 1 / (2 : ℝ) ^ (k - 1) ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    linarith
  have hr1 : 1 - 1 / (2 : ℝ) ^ (k - 1) < 1 := by
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (k - 1) := by positivity
    linarith
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1

/-- Total-variation convergence to stationarity from any starting point `s : S`. -/
theorem tendsto_tvDist_pow_comp_dirac_nearestStationary (θ : ProbabilityMeasure S) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k) (s : S) :
    Tendsto
      (fun t : ℕ ↦ tvDist ((nearestKernel θ j k ^ t : Kernel S S) ∘ₘ Measure.dirac s)
        (nearestStationary θ j k : Measure S) / 2)
      atTop (𝓝 0) :=
  tendsto_tvDist_pow_comp_nearestStationary θ hj1 hjk hk
    ⟨Measure.dirac s, Measure.dirac.isProbabilityMeasure⟩

/-- Lower bound $\theta(A)^k \le \pi_{j,k}(\theta)(A)$ for all sets `A : Set S`. -/
theorem pow_apply_le_nearestStationary (θ : ProbabilityMeasure S) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k) (A : Set S) :
    (θ : Measure S) A ^ k ≤ (nearestStationary θ j k : Measure S) A := by
  let π : Measure S := (nearestStationary θ j k : Measure S)
  let B : Set S := toMeasurable π A
  have hB : MeasurableSet B := measurableSet_toMeasurable π A
  have hAB : A ⊆ B := subset_toMeasurable π A
  have hπB : π B = π A := measure_toMeasurable A
  have hinv := (nearestStationary_invariant θ hj1 hjk hk).def
  calc
    (θ : Measure S) A ^ k ≤ (θ : Measure S) B ^ k := by gcongr
    _ = ∫⁻ _, (θ : Measure S) B ^ k ∂π := by simp [π]
    _ ≤ ∫⁻ s, nearestKernel θ j k s B ∂π :=
      lintegral_mono fun s ↦ pow_apply_le_nearestKernel hj1 hjk s hB
    _ = (π.bind (nearestKernel θ j k)) B :=
      (Measure.bind_apply hB (Kernel.aemeasurable _)).symm
    _ = π B := by rw [hinv]
    _ = π A := hπB

/-- Upper bound $\pi_{j,k}(\theta)(A) \le k \cdot \theta(A)$ for all sets `A : Set S`. -/
theorem nearestStationary_le_mul (θ : ProbabilityMeasure S) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k) (A : Set S) :
    (nearestStationary θ j k : Measure S) A ≤ (k : ℝ≥0∞) * (θ : Measure S) A := by
  let π : Measure S := (nearestStationary θ j k : Measure S)
  let B : Set S := toMeasurable (θ : Measure S) A
  have hB : MeasurableSet B := measurableSet_toMeasurable (θ : Measure S) A
  have hAB : A ⊆ B := subset_toMeasurable (θ : Measure S) A
  have hθB : (θ : Measure S) B = (θ : Measure S) A := measure_toMeasurable A
  have hinv := (nearestStationary_invariant θ hj1 hjk hk).def
  calc
    π A ≤ π B := measure_mono hAB
    _ = (π.bind (nearestKernel θ j k)) B := by rw [hinv]
    _ = ∫⁻ s, nearestKernel θ j k s B ∂π := Measure.bind_apply hB (Kernel.aemeasurable _)
    _ ≤ ∫⁻ _, (k : ℝ≥0∞) * (θ : Measure S) B ∂π :=
      lintegral_mono fun s ↦ nearestKernel_le_mul hj1 hjk s hB
    _ = (k : ℝ≥0∞) * (θ : Measure S) B := by simp [π]
    _ = (k : ℝ≥0∞) * (θ : Measure S) A := by rw [hθB]

/-- `nearestStationary θ j k` is absolutely continuous with respect to `θ`. -/
theorem nearestStationary_absolutelyContinuous (θ : ProbabilityMeasure S) (j k : ℕ) :
    (nearestStationary θ j k : Measure S) ≪ (θ : Measure S) := by
  by_cases h : 1 ≤ j ∧ j ≤ k ∧ 2 ≤ k
  · refine Measure.AbsolutelyContinuous.mk fun A _ hθA ↦ ?_
    exact le_bot_iff.mp ((nearestStationary_le_mul θ h.1 h.2.1 h.2.2 A).trans (by simp [hθA]))
  · rw [nearestStationary_of_not θ h]

/-- `θ` is absolutely continuous with respect to `nearestStationary θ j k`. -/
theorem absolutelyContinuous_nearestStationary (θ : ProbabilityMeasure S) (j k : ℕ) :
    (θ : Measure S) ≪ (nearestStationary θ j k : Measure S) := by
  by_cases h : 1 ≤ j ∧ j ≤ k ∧ 2 ≤ k
  · refine Measure.AbsolutelyContinuous.mk fun A _ hπA ↦ ?_
    have hpow : (θ : Measure S) A ^ k = 0 :=
      le_bot_iff.mp ((pow_apply_le_nearestStationary θ h.1 h.2.1 h.2.2 A).trans (by simp [hπA]))
    by_contra h0
    exact (ENNReal.pow_pos (pos_iff_ne_zero.mpr h0) k).ne' hpow
  · rw [nearestStationary_of_not θ h]

/-- `nearestStationary θ j k` and `θ` have the exact same topological support. -/
theorem support_nearestStationary (θ : ProbabilityMeasure S) (j k : ℕ) :
    Measure.support (nearestStationary θ j k : Measure S) = Measure.support (θ : Measure S) :=
  le_antisymm (nearestStationary_absolutelyContinuous θ j k).support_mono
    (absolutelyContinuous_nearestStationary θ j k).support_mono

end StationaryMap

end Papers.arxiv_2403_18153
