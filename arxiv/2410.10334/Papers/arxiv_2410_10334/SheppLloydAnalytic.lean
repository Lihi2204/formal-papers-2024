module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Ray, "Component Spectrum of Large
   Sparse Uniformly Random Magical Squares", arXiv:2410.10334, https://arxiv.org/abs/2410.10334v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.OneSidedTauberian
public import Papers.arxiv_2410_10334.EdgeColoring
public import Papers.arxiv_2410_10334.PermutationTauberian
public import Papers.arxiv_2410_10334.PoissonizedPermutation
public import Papers.arxiv_2410_10334.SheppLloydIntegral

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration

/-!
# Shepp–Lloyd Integral Representation, Squeeze Asymptotics, and Normalized Component Moments

Formalizes the analytic Shepp–Lloyd argument from Section 3 (`main.tex` L515–596, including
`\label{express}`) of Souvik Ray, *Component Spectrum
of Large Sparse Uniformly Random Magical Squares* (`arXiv:2410.10334v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), building on `SheppLloydIntegral`.

## Main declarations

* Poissonized largest-cycle formulas:
  `integral_largestCycleLength_pow_mul_geomPermMeasure_eq_express`,
  `integral_largestCycleLength_pow_mul_geomPermMeasure_eq_express2`,
  `integral_largestCycleLength_pow_mul_geomPermMeasure_eq_express3`.
* Shepp–Lloyd squeeze and moment convergence: `sheppLloyd_squeeze_bounds`,
  `tendsto_neg_log_pow_mul_integral_geomPermMeasure`,
  `integral_geomPermMeasure_largestCycleLength_pow_eq_tsum`,
  `tendsto_one_sub_rpow_mul_tsum_weightedLargestCycleMoment_diff`,
  `tendsto_weightedLargestCycleMoment_div_rpow`,
  `tendsto_integral_largestComponentSize_div_pow`.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.10334v1`, Section 3):

* Equations `\label{express}`, `\label{express3}` (`L520–557`):
  `integral_largestCycleLength_pow_mul_geomPermMeasure_eq_express`,
  `integral_largestCycleLength_pow_mul_geomPermMeasure_eq_express2`,
  `integral_largestCycleLength_pow_mul_geomPermMeasure_eq_express3`.
* Shepp–Lloyd squeeze & Poissonized asymptotic (`L558–575`): `sheppLloyd_squeeze_bounds`,
  `tendsto_neg_log_pow_mul_integral_geomPermMeasure`.
* Tauberian step & normalized component moments (`L576–582`, `L517–519`):
  `integral_geomPermMeasure_largestCycleLength_pow_eq_tsum`,
  `tendsto_one_sub_rpow_mul_tsum_weightedLargestCycleMoment_diff`,
  `tendsto_weightedLargestCycleMoment_div_rpow`,
  `tendsto_integral_largestComponentSize_div_pow`.

## Formalization Notes (`arXiv:2410.10334v1`)

* (`main.tex` L512): the limiting moment formula prints $\sqrt{e} / (2 \Gamma(m + 1/2))$
  instead of $\sqrt{\pi} / (2 \Gamma(m + 1/2))$ (since $(n!)^2 / H(n, 2) \sim \sqrt{\pi / e}
  \, n^{1/2}$ cancels $\sqrt{e}$ in $\gamma_m$). We prove the true $\sqrt{\pi}$ limit in
  `tendsto_integral_largestComponentSize_div_pow`.
* (`main.tex` L532–535, L563): `\label{express}` asserts the $j \ge 2$ summand formula also
  holds at $j = 1$, which overlooks that $c_{-1}(\Pi_x) = \sum_{k \ge 2} c_k(\Pi_x)$ excludes
  $1$-cycles. At $j = 1$, $\mathbb{E}[2^{-c_{-1}(\Pi_x)} \mathbf{1}(L(\Pi_x) = 1)] =
  (1 - x)(e^x - 1)$ exceeds the printed $j = 1$ summand $(1 - x)(e^x - e^{x/2})$ by
  $(1 - x)(e^{x/2} - 1) > 0$, so `\label{express}`–`\label{express3}` carry that exact
  additive term and the upper squeeze bound `≤ S_U(x)` on L563 fails for small $x \in (0, 1)$
  while holding with the additive remainder $(-\log x)^m (1 - x)^{1/2} (e^{x/2} - 1) \to 0$.
* (`main.tex` L590–595): the $t = 1$ substitution in `\label{diff}` prints $e^{-x/2}$ instead of
  $e^{x/2}$; the needed lower bound `exists_bound_weightedLargestCycleMoment_diff` is proved
  unconditionally in `PermutationTauberian.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Finset NNReal Nat Papers.arxiv_2410_10334 Topology

namespace Papers.arxiv_2410_10334

/-! ### 3. Poissonized Formula -/

section PoissonizedFormula

private lemma measurable_sigmaMk_perm (n : ℕ) :
    Measurable (@Sigma.mk ℕ (fun m ↦ Equiv.Perm (Fin m)) n) :=
  fun _ _ ↦ trivial

private lemma measurable_sigma_of_perm
    {β : Type*} [MeasurableSpace β] (f : (Σ n : ℕ, Equiv.Perm (Fin n)) → β) :
    Measurable f :=
  fun _ _ ↦ MeasurableSpace.measurableSet_iInf.mpr fun _ ↦ trivial

/-- For `x ∈ (0, 1)` and `m : ℕ`, $(L(\Pi_x))^m 2^{-c_{-1}(\Pi_x)}$ is integrable under
`geomPermMeasure x`. -/
theorem integrable_largestCycleLength_pow_mul_geomPermMeasure (m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun p : Σ n : ℕ, Equiv.Perm (Fin n) ↦
        ((largestCycleLength p.2 : ℝ) ^ m) * (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ)))
      (geomPermMeasure x) := by
  let f : (Σ n : ℕ, Equiv.Perm (Fin n)) → ℝ := fun p ↦
    ((largestCycleLength p.2 : ℝ) ^ m) * (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ))
  let μn : ℕ → Measure (Σ n : ℕ, Equiv.Perm (Fin n)) := fun n ↦
    ENNReal.ofReal ((1 - x) * x ^ n) •
      ((Equiv.Perm.uniformMeasure (Fin n)).map (@Sigma.mk ℕ (fun k ↦ Equiv.Perm (Fin k)) n))
  have hf_meas : Measurable f := measurable_sigma_of_perm f
  have hpiece : ∀ n : ℕ, Integrable f (μn n) := fun n ↦ by
    refine ((integrable_map_measure hf_meas.aestronglyMeasurable
      (measurable_sigmaMk_perm n).aemeasurable).mpr ?_).smul_measure ENNReal.ofReal_ne_top
    exact Equiv.Perm.integrable_uniformMeasure _
  have hnorm_le : ∀ n : ℕ, ∫ p, ‖f p‖ ∂μn n ≤ (1 - x) * ((n : ℝ) ^ m * x ^ n) := fun n ↦ by
    have hw_nn : 0 ≤ (1 - x) * x ^ n := mul_nonneg (sub_nonneg.mpr hx.2.le) (pow_nonneg hx.1.le n)
    rw [integral_smul_measure, ENNReal.toReal_ofReal hw_nn, smul_eq_mul,
      integral_map (measurable_sigmaMk_perm n).aemeasurable
        hf_meas.norm.aestronglyMeasurable]
    have hpt : ∀ π : Equiv.Perm (Fin n), ‖f ⟨n, π⟩‖ ≤ (n : ℝ) ^ m := fun π ↦ by
      have hnn : 0 ≤ f ⟨n, π⟩ :=
        mul_nonneg (pow_nonneg (Nat.cast_nonneg _) m) (Real.rpow_pos_of_pos two_pos _).le
      rw [Real.norm_of_nonneg hnn]
      have hL : (largestCycleLength π : ℝ) ^ m ≤ (n : ℝ) ^ m :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (largestCycleLength_le π)) m
      have h2 : (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (Nat.cast_nonneg _))
      exact mul_le_of_le_one_right (pow_nonneg (Nat.cast_nonneg _) m) h2 |>.trans hL
    have hint_le : ∫ π : Equiv.Perm (Fin n), ‖f ⟨n, π⟩‖ ∂Equiv.Perm.uniformMeasure (Fin n) ≤
        (n : ℝ) ^ m := by
      calc ∫ π : Equiv.Perm (Fin n), ‖f ⟨n, π⟩‖ ∂Equiv.Perm.uniformMeasure (Fin n)
        _ ≤ ∫ _π : Equiv.Perm (Fin n), (n : ℝ) ^ m ∂Equiv.Perm.uniformMeasure (Fin n) :=
            integral_mono (Equiv.Perm.integrable_uniformMeasure _)
              (Equiv.Perm.integrable_uniformMeasure _) hpt
        _ = (n : ℝ) ^ m := by simp
    calc ((1 - x) * x ^ n) *
          ∫ π : Equiv.Perm (Fin n), ‖f ⟨n, π⟩‖ ∂Equiv.Perm.uniformMeasure (Fin n)
      _ ≤ ((1 - x) * x ^ n) * (n : ℝ) ^ m := mul_le_mul_of_nonneg_left hint_le hw_nn
      _ = (1 - x) * ((n : ℝ) ^ m * x ^ n) := by ring
  have hdom : Summable (fun n : ℕ ↦ (1 - x) * ((n : ℝ) ^ m * x ^ n)) :=
    (summable_pow_mul_geometric_of_norm_lt_one m
      (by rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2 : ‖x‖ < 1)).mul_left (1 - x)
  have hsum : Summable (fun n : ℕ ↦ ∫ p, ‖f p‖ ∂μn n) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_le hdom
  rw [geomPermMeasure_def]
  exact integrable_sum_measure hpiece hsum

private lemma largestCycleLength_eq_succ_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ) :
    largestCycleLength π = j + 1 ↔
      0 < permCycleCount π (j + 1) ∧ ∀ k : ℕ, j + 1 < k → permCycleCount π k = 0 := by
  let S : Set ℕ := {k : ℕ | 1 ≤ k ∧ 0 < permCycleCount π k}
  have hbdd : BddAbove S := ⟨n, fun k hk ↦ by_contra fun hgt ↦ by
    have := permCycleCount_eq_zero_of_gt π (not_le.mp hgt)
    have := hk.2
    omega⟩
  rw [largestCycleLength_def]
  change sSup S = j + 1 ↔ _
  constructor
  · intro hL
    have hne : S.Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      rw [hem] at hL
      change sSup (∅ : Set ℕ) = j + 1 at hL
      simp at hL
    have hmem : j + 1 ∈ S := hL ▸ Nat.sSup_mem hne hbdd
    refine ⟨hmem.2, fun k hk ↦ by_contra fun hnz ↦ ?_⟩
    have hkS : k ∈ S := ⟨by omega, Nat.pos_of_ne_zero hnz⟩
    have hle : k ≤ sSup S := le_csSup hbdd hkS
    rw [hL] at hle
    omega
  · rintro ⟨hj, hk⟩
    have hjS : j + 1 ∈ S := ⟨by omega, hj⟩
    refine le_antisymm (csSup_le ⟨j + 1, hjS⟩ fun k hkS ↦ by_contra fun hgt ↦ ?_)
      (le_csSup hbdd hjS)
    have := hk k (not_le.mp hgt)
    have := hkS.2
    omega

private lemma nonFixedCycleCount_eq_sum_of_largestCycleLength_eq {n : ℕ} (π : Equiv.Perm (Fin n))
    {j : ℕ} (hL : largestCycleLength π = j + 1) :
    nonFixedCycleCount π = ∑ i ∈ Finset.Icc 2 (j + 1), permCycleCount π i := by
  obtain ⟨hpos, hzero⟩ := (largestCycleLength_eq_succ_iff π j).mp hL
  have hjn : j + 1 ≤ n := by_contra fun hgt ↦ by
    have := permCycleCount_eq_zero_of_gt π (not_le.mp hgt)
    omega
  rw [nonFixedCycleCount_eq_sum]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hjn) fun i hi hnmem ↦ ?_
  have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
  have hgt : j + 1 < i := by
    by_contra hle
    exact hnmem (Finset.mem_Icc.mpr ⟨hi2, not_lt.mp hle⟩)
  exact hzero i hgt

private lemma integral_one_poissonMeasure (r : ℝ≥0) :
    ∫ _c : ℕ, (1 : ℝ) ∂poissonMeasure r = 1 := by
  simp

private lemma integral_ite_zero_poissonMeasure (r : ℝ≥0) :
    ∫ c : ℕ, (if c = 0 then (1 : ℝ) else 0) ∂poissonMeasure r = Real.exp (-(r : ℝ)) := by
  rw [integral_poissonMeasure]
  simp_rw [smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [tsum_eq_single 0 (fun c hc ↦ ite_eq_right hc), ite_eq_left rfl, pow_zero, Nat.factorial_zero,
    Nat.cast_one, mul_one, div_one]

private lemma integral_ite_pos_poissonMeasure (r : ℝ≥0) :
    ∫ c : ℕ, (if 0 < c then (1 : ℝ) else 0) ∂poissonMeasure r = 1 - Real.exp (-(r : ℝ)) := by
  have hfun : (fun c : ℕ ↦ if 0 < c then (1 : ℝ) else 0) =
      fun c : ℕ ↦ (1 : ℝ) - if c = 0 then 1 else 0 := by
    ext c; cases c <;> simp
  rw [hfun, integral_sub (integrable_const _) (Integrable.of_bound
      (measurable_of_countable _).aestronglyMeasurable 1 (Eventually.of_forall fun c ↦ by
        split_ifs <;> norm_num)),
    integral_one_poissonMeasure, integral_ite_zero_poissonMeasure]

private lemma integral_two_rpow_neg_poissonMeasure (r : ℝ≥0) :
    ∫ c : ℕ, (2 : ℝ) ^ (-(c : ℝ)) ∂poissonMeasure r = Real.exp (-(r : ℝ) / 2) := by
  rw [integral_poissonMeasure]
  have hhas : HasSum (fun c : ℕ ↦ (Real.exp (-r) * (r : ℝ) ^ c / (c ! : ℝ)) • (2 : ℝ) ^ (-(c : ℝ)))
      (Real.exp (-(r : ℝ) / 2)) := by
    have hpow := TauCeti.Probability.hasSum_pow_poissonMeasure r (1 / 2 : ℝ)
    rw [show ((1 / 2 : ℝ) - 1) * (r : ℝ) = -(r : ℝ) / 2 by ring] at hpow
    refine hpow.congr_fun fun c ↦ ?_
    rw [smul_eq_mul, Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]
  exact hhas.tsum_eq

private lemma integral_ite_pos_two_rpow_neg_poissonMeasure (r : ℝ≥0) :
    ∫ c : ℕ, (if 0 < c then (2 : ℝ) ^ (-(c : ℝ)) else 0) ∂poissonMeasure r =
      Real.exp (-(r : ℝ) / 2) - Real.exp (-(r : ℝ)) := by
  have hfun : (fun c : ℕ ↦ if 0 < c then (2 : ℝ) ^ (-(c : ℝ)) else 0) =
      fun c : ℕ ↦ (2 : ℝ) ^ (-(c : ℝ)) - if c = 0 then 1 else 0 := by
    ext c; cases c <;> simp
  have hint1 : Integrable (fun c : ℕ ↦ (2 : ℝ) ^ (-(c : ℝ))) (poissonMeasure r) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Eventually.of_forall fun c ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos two_pos _)]
        exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (Nat.cast_nonneg _)))
  have hint2 : Integrable (fun c : ℕ ↦ if c = 0 then (1 : ℝ) else 0) (poissonMeasure r) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Eventually.of_forall fun c ↦ by split_ifs <;> norm_num)
  rw [hfun, integral_sub hint1 hint2, integral_two_rpow_neg_poissonMeasure,
    integral_ite_zero_poissonMeasure]

private lemma tendsto_lambdaPartial {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun N : ℕ ↦ lambdaPartial N x) atTop (𝓝 (lambdaInf x)) := by
  have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one hx).tendsto_sum_nat
  rw [← lambdaInf_def] at hlog
  refine hlog.congr fun N ↦ ?_
  rw [lambdaPartial_def]
  refine Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
      by have := Finset.mem_Icc.mp hk; omega⟩)
    (fun k _ ↦ by push_cast; rfl)

private lemma setIntegral_largestCycle_succ_aux (j : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ p in {p : Σ n : ℕ, Equiv.Perm (Fin n) | largestCycleLength p.2 = j + 1},
        (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ)) ∂geomPermMeasure x =
      if j = 0 then (1 - x) * (Real.exp x - 1)
      else Real.exp (x / 2) *
        Real.exp (-(lambdaInf x - lambdaPartial (j + 1) x) - lambdaPartial (j + 1) x / 2) *
        (1 - Real.exp (-x ^ (j + 1) / (2 * ((j + 1 : ℕ) : ℝ)))) := by
  have : IsProbabilityMeasure (geomPermMeasure x) := isProbabilityMeasure_geomPermMeasure hx
  let A : Set (Σ n : ℕ, Equiv.Perm (Fin n)) := {p | largestCycleLength p.2 = j + 1}
  let B : ℕ → Set (Σ n : ℕ, Equiv.Perm (Fin n)) := fun M ↦
    {p | 0 < permCycleCount p.2 (j + 1) ∧
      ∀ k ∈ Finset.Icc (j + 2) (j + 1 + M), permCycleCount p.2 k = 0}
  let g : (Σ n : ℕ, Equiv.Perm (Fin n)) → ℝ := fun p ↦
    (2 : ℝ) ^ (-(∑ i ∈ Finset.Icc 2 (j + 1), permCycleCount p.2 i : ℝ))
  have hA_meas : MeasurableSet A := measurable_sigma_of_perm _ (measurableSet_singleton _)
  have hset_eq : ∫ p in A, (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ)) ∂geomPermMeasure x =
      ∫ p, A.indicator g p ∂geomPermMeasure x := by
    rw [← integral_indicator hA_meas]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ A
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp,
        nonFixedCycleCount_eq_sum_of_largestCycleLength_eq p.2 hp]
      push_cast; rfl
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
  have hlim_F : ∀ p : Σ n : ℕ, Equiv.Perm (Fin n),
      Tendsto (fun M : ℕ ↦ (B M).indicator g p) atTop (𝓝 (A.indicator g p)) := fun p ↦ by
    by_cases hp : p ∈ A
    · have hpB : ∀ M : ℕ, p ∈ B M := fun M ↦ by
        obtain ⟨hpos, hzero⟩ := (largestCycleLength_eq_succ_iff p.2 j).mp hp
        exact ⟨hpos, fun k hk ↦ hzero k (by have := (Finset.mem_Icc.mp hk).1; omega)⟩
      exact tendsto_const_nhds.congr fun M ↦ by
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hpB M)]
    · have hp_not : ∃ M₀ : ℕ, ∀ M ≥ M₀, p ∉ B M := by
        by_cases hpos : 0 < permCycleCount p.2 (j + 1)
        · have hnot : ¬ ∀ k, j + 1 < k → permCycleCount p.2 k = 0 := fun h ↦
            hp ((largestCycleLength_eq_succ_iff p.2 j).mpr ⟨hpos, h⟩)
          push Not at hnot
          obtain ⟨k, hkj, hknz⟩ := hnot
          refine ⟨k - (j + 1), fun M hM hpB ↦ hknz ?_⟩
          exact hpB.2 k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        · exact ⟨0, fun _ _ hpB ↦ hpos hpB.1⟩
      obtain ⟨M₀, hM₀⟩ := hp_not
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop M₀).mono fun M hM ↦ ?_)
      dsimp only; rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (hM₀ M hM)]
  have hF_dom : Tendsto (fun M : ℕ ↦ ∫ p, (B M).indicator g p ∂geomPermMeasure x) atTop
      (𝓝 (∫ p, A.indicator g p ∂geomPermMeasure x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun M ↦ (measurable_sigma_of_perm _).aestronglyMeasurable) (integrable_const 1)
      (fun M ↦ Eventually.of_forall fun p ↦ ?_) (Eventually.of_forall hlim_F)
    by_cases hp : p ∈ B M
    · rw [Set.indicator_of_mem hp, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos two_pos _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (by positivity))
    · rw [Set.indicator_of_notMem hp, norm_zero]; norm_num
  let factor (M : ℕ) (i : Fin (j + 1 + M)) (c : ℕ) : ℝ :=
    if i.1 + 1 = j + 1 then
      if j = 0 then (if 0 < c then 1 else 0)
      else (if 0 < c then (2 : ℝ) ^ (-(c : ℝ)) else 0)
    else if i.1 + 1 ≤ j then
      if i.1 + 1 = 1 then 1 else (2 : ℝ) ^ (-(c : ℝ))
    else
      if c = 0 then 1 else 0
  have hprod_eq : ∀ (M : ℕ) (p : Σ n : ℕ, Equiv.Perm (Fin n)),
      (B M).indicator g p = ∏ i : Fin (j + 1 + M), factor M i (permCycleCount p.2 (i.1 + 1)) := by
    intro M p
    by_cases hp : p ∈ B M
    · rw [Set.indicator_of_mem hp]
      have hfactor_mem : ∀ i : Fin (j + 1 + M),
          factor M i (permCycleCount p.2 (i.1 + 1)) =
            if 2 ≤ i.1 + 1 ∧ i.1 + 1 ≤ j + 1 then
              (2 : ℝ) ^ (-(permCycleCount p.2 (i.1 + 1) : ℝ))
            else 1 := fun i ↦ by
        dsimp only [factor]
        rcases lt_trichotomy (i.1 + 1) (j + 1) with hlt | heq | hgt
        · have hne : i.1 + 1 ≠ j + 1 := hlt.ne
          have hle : i.1 + 1 ≤ j := by omega
          rw [ite_eq_right hne, ite_eq_left hle]
          by_cases h1 : i.1 + 1 = 1
          · rw [ite_eq_left h1, ite_eq_right (by omega)]
          · rw [ite_eq_right h1, ite_eq_left ⟨by omega, by omega⟩]
        · rw [ite_eq_left heq]
          have hpos_i : 0 < permCycleCount p.2 (i.1 + 1) := by rw [heq]; exact hp.1
          by_cases hj0 : j = 0
          · rw [ite_eq_left hj0, ite_eq_left hpos_i, ite_eq_right (by omega)]
          · rw [ite_eq_right hj0, ite_eq_left hpos_i, ite_eq_left ⟨by omega, by omega⟩]
        · have hne : i.1 + 1 ≠ j + 1 := hgt.ne'
          have hnle : ¬ i.1 + 1 ≤ j := by omega
          have hk0 : permCycleCount p.2 (i.1 + 1) = 0 :=
            hp.2 (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          rw [ite_eq_right hne, ite_eq_right hnle, ite_eq_left hk0, ite_eq_right (by omega)]
      simp_rw [hfactor_mem]
      rw [← Finset.prod_filter (p := fun i : Fin (j + 1 + M) ↦ 2 ≤ i.1 + 1 ∧ i.1 + 1 ≤ j + 1)
          (s := Finset.univ) (f := fun i ↦ (2 : ℝ) ^ (-(permCycleCount p.2 (i.1 + 1) : ℝ)))]
      have hbij : ∏ i ∈ Finset.univ.filter
            (fun i : Fin (j + 1 + M) ↦ 2 ≤ i.1 + 1 ∧ i.1 + 1 ≤ j + 1),
            (2 : ℝ) ^ (-(permCycleCount p.2 (i.1 + 1) : ℝ)) =
          ∏ k ∈ Finset.Icc 2 (j + 1), (2 : ℝ) ^ (-(permCycleCount p.2 k : ℝ)) :=
        Finset.prod_bij (fun i _ ↦ i.1 + 1)
          (fun i hi ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext (by omega))
          (fun k hk ↦ ⟨⟨k - 1, by have := (Finset.mem_Icc.mp hk).2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := Finset.mem_Icc.mp hk; dsimp; omega⟩,
            by have := Finset.mem_Icc.mp hk; dsimp; omega⟩)
          (fun _ _ ↦ rfl)
      rw [hbij]
      dsimp only [g]
      have hprod_sum : ∀ s : Finset ℕ, (∏ k ∈ s, (2 : ℝ) ^ (-(permCycleCount p.2 k : ℝ))) =
          (2 : ℝ) ^ (-(∑ k ∈ s, permCycleCount p.2 k : ℝ)) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          rw [neg_add, Real.rpow_add two_pos, ih]
      exact (hprod_sum (Finset.Icc 2 (j + 1))).symm
    · rw [Set.indicator_of_notMem hp]
      by_cases hpos : 0 < permCycleCount p.2 (j + 1)
      · have hnot : ¬ ∀ k ∈ Finset.Icc (j + 2) (j + 1 + M), permCycleCount p.2 k = 0 := fun h ↦
          hp ⟨hpos, h⟩
        push Not at hnot
        obtain ⟨k, hk_mem, hknz⟩ := hnot
        have hk_icc := Finset.mem_Icc.mp hk_mem
        let ik : Fin (j + 1 + M) := ⟨k - 1, by omega⟩
        have hfk0 : factor M ik (permCycleCount p.2 (ik.1 + 1)) = 0 := by
          dsimp only [factor, ik]
          rw [show k - 1 + 1 = k by omega, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right hknz]
        exact (Finset.prod_eq_zero (Finset.mem_univ ik) hfk0).symm
      · let ij : Fin (j + 1 + M) := ⟨j, by omega⟩
        have hfj0 : factor M ij (permCycleCount p.2 (ij.1 + 1)) = 0 := by
          dsimp only [factor, ij]
          rw [ite_eq_left rfl]
          split_ifs <;> simp_all
        exact (Finset.prod_eq_zero (Finset.mem_univ ij) hfj0).symm
  have hindep : ∀ M : ℕ,
      iIndepFun (fun (i : Fin (j + 1 + M)) (p : Σ n : ℕ, Equiv.Perm (Fin n)) ↦
        permCycleCount p.2 (i.1 + 1)) (geomPermMeasure x) := fun M ↦ by
    have hinj : Function.Injective (fun i : Fin (j + 1 + M) ↦ Nat.succPNat i.1) :=
      fun _ _ h ↦ Fin.ext (by have := congrArg PNat.val h; change _ + 1 = _ + 1 at this; omega)
    exact (iIndepFun_permCycleCount_geomPermMeasure hx).precomp hinj
  have hint_indep : ∀ M : ℕ, ∫ p, (B M).indicator g p ∂geomPermMeasure x =
      ∏ i : Fin (j + 1 + M),
        ∫ p, factor M i (permCycleCount p.2 (i.1 + 1)) ∂geomPermMeasure x := fun M ↦ by
    simp_rw [hprod_eq M]
    exact (hindep M).integral_fun_prod_comp
      (fun i ↦ (measurable_sigma_of_perm _).aemeasurable)
      (fun i ↦ (measurable_of_countable _).aestronglyMeasurable)
  let r : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal (x ^ k / (k : ℝ))
  have hr_coe : ∀ k : ℕ, 1 ≤ k → (r k : ℝ) = x ^ k / (k : ℝ) := fun k _ ↦
    Real.coe_toNNReal _ (div_nonneg (pow_nonneg hx.1.le k) (Nat.cast_nonneg k))
  have hlaw_int : ∀ (M : ℕ) (i : Fin (j + 1 + M)),
      ∫ p, factor M i (permCycleCount p.2 (i.1 + 1)) ∂geomPermMeasure x =
        ∫ c : ℕ, factor M i c ∂poissonMeasure (r (i.1 + 1)) := fun M i ↦ by
    have hlaw := hasLaw_permCycleCount_geomPermMeasure hx ⟨i.1 + 1, Nat.succ_pos _⟩
    exact (integral_map hlaw.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable).symm.trans
      (by rw [hlaw.map_eq]; rfl)
  have hprod_eval : ∀ M : ℕ, ∫ p, (B M).indicator g p ∂geomPermMeasure x =
      (if j = 0 then (1 - Real.exp (-x))
       else Real.exp (x / 2 - lambdaPartial (j + 1) x / 2) *
         (1 - Real.exp (-x ^ (j + 1) / (2 * ((j + 1 : ℕ) : ℝ))))) *
      Real.exp (-(lambdaPartial (j + 1 + M) x - lambdaPartial (j + 1) x)) := fun M ↦ by
    rw [hint_indep M]
    simp_rw [hlaw_int M]
    have hsplit : ∀ f0 : Fin (j + 1 + M) → ℝ,
        (∏ i : Fin (j + 1 + M), f0 i) =
          (∏ i ∈ Finset.univ.filter (fun i : Fin (j + 1 + M) ↦ i.1 + 1 ≤ j + 1), f0 i) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (j + 1 + M) ↦ j + 2 ≤ i.1 + 1), f0 i) := by
      intro f0
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun i : Fin (j + 1 + M) ↦ i.1 + 1 ≤ j + 1)]
      congr 2; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hsplit]
    have htail : (∏ i ∈ Finset.univ.filter (fun i : Fin (j + 1 + M) ↦ j + 2 ≤ i.1 + 1),
          ∫ c : ℕ, factor M i c ∂poissonMeasure (r (i.1 + 1))) =
        Real.exp (-(lambdaPartial (j + 1 + M) x - lambdaPartial (j + 1) x)) := by
      have hterm_t : ∀ i ∈ Finset.univ.filter (fun i : Fin (j + 1 + M) ↦ j + 2 ≤ i.1 + 1),
          (∫ c : ℕ, factor M i c ∂poissonMeasure (r (i.1 + 1))) =
            Real.exp (-(x ^ (i.1 + 1) / ((i.1 + 1 : ℕ) : ℝ))) := fun i hi ↦ by
        have hi2 : j + 2 ≤ i.1 + 1 := (Finset.mem_filter.mp hi).2
        have hfun : factor M i = fun c : ℕ ↦ if c = 0 then (1 : ℝ) else 0 := by
          ext c; dsimp only [factor]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [hfun, integral_ite_zero_poissonMeasure, hr_coe _ (by omega)]
      rw [Finset.prod_congr rfl hterm_t]
      have hbij : (∏ i ∈ Finset.univ.filter (fun i : Fin (j + 1 + M) ↦ j + 2 ≤ i.1 + 1),
            Real.exp (-(x ^ (i.1 + 1) / ((i.1 + 1 : ℕ) : ℝ)))) =
          ∏ k ∈ Finset.Icc (j + 2) (j + 1 + M), Real.exp (-(x ^ k / (k : ℝ))) :=
        Finset.prod_bij (fun i _ ↦ i.1 + 1)
          (fun i hi ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by omega))
          (fun k hk ↦ ⟨⟨k - 1, by have := (Finset.mem_Icc.mp hk).2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := (Finset.mem_Icc.mp hk).1; dsimp; omega⟩,
            by have := (Finset.mem_Icc.mp hk).1; dsimp; omega⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, ← Real.exp_sum, Finset.sum_neg_distrib]
      congr 1
      have hsub : lambdaPartial (j + 1 + M) x - lambdaPartial (j + 1) x =
          ∑ k ∈ Finset.Icc (j + 2) (j + 1 + M), x ^ k / (k : ℝ) := by
        rw [lambdaPartial_def, lambdaPartial_def]
        have hU : Finset.Icc 1 (j + 1 + M) =
            Finset.Icc 1 (j + 1) ∪ Finset.Icc (j + 2) (j + 1 + M) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hd : Disjoint (Finset.Icc 1 (j + 1)) (Finset.Icc (j + 2) (j + 1 + M)) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_Icc] at hk1 hk2; omega
        rw [hU, Finset.sum_union hd]; ring
      rw [hsub]
    rw [htail]
    congr 1
    by_cases hj0 : j = 0
    · subst hj0
      rw [ite_eq_left rfl]
      have hsing : Finset.univ.filter (fun i : Fin (0 + 1 + M) ↦ i.1 + 1 ≤ 0 + 1) =
          {⟨0, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      rw [hsing, Finset.prod_singleton]
      have hfun : factor M ⟨0, by omega⟩ = fun c : ℕ ↦ if 0 < c then (1 : ℝ) else 0 := by
        ext c; simp [factor]
      rw [hfun, integral_ite_pos_poissonMeasure, hr_coe _ le_rfl]
      simp
    · rw [ite_eq_right hj0]
      have hmemj : (⟨j, by omega⟩ : Fin (j + 1 + M)) ∈
          Finset.univ.filter (fun i : Fin (j + 1 + M) ↦ i.1 + 1 ≤ j + 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      rw [← Finset.mul_prod_erase _ _ hmemj]
      have hlast : ∫ c : ℕ, factor M ⟨j, by omega⟩ c ∂poissonMeasure (r (j + 1)) =
          Real.exp (-(x ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) / 2) *
            (1 - Real.exp (-x ^ (j + 1) / (2 * ((j + 1 : ℕ) : ℝ)))) := by
        have hfun : factor M ⟨j, by omega⟩ =
            fun c : ℕ ↦ if 0 < c then (2 : ℝ) ^ (-(c : ℝ)) else 0 := by
          ext c; dsimp only [factor]; rw [ite_eq_left rfl, ite_eq_right hj0]
        rw [hfun, integral_ite_pos_two_rpow_neg_poissonMeasure, hr_coe _ (by omega)]
        rw [show -x ^ (j + 1) / (2 * ((j + 1 : ℕ) : ℝ)) =
              -(x ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) / 2 by ring,
          show Real.exp (-(x ^ (j + 1) / ((j + 1 : ℕ) : ℝ))) =
              Real.exp (-(x ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) / 2) *
                Real.exp (-(x ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) / 2) by
            rw [← Real.exp_add]; congr 1; ring]
        ring
      have hrest : (∏ i ∈ (Finset.univ.filter (fun i : Fin (j + 1 + M) ↦ i.1 + 1 ≤ j + 1)).erase
            ⟨j, by omega⟩, ∫ c : ℕ, factor M i c ∂poissonMeasure (r (i.1 + 1))) =
          Real.exp (-(lambdaPartial j x - x) / 2) := by
        have hterm_r : ∀ i ∈ (Finset.univ.filter
              (fun i : Fin (j + 1 + M) ↦ i.1 + 1 ≤ j + 1)).erase ⟨j, by omega⟩,
            (∫ c : ℕ, factor M i c ∂poissonMeasure (r (i.1 + 1))) =
              Real.exp (-(if i.1 + 1 = 1 then 0 else x ^ (i.1 + 1) / ((i.1 + 1 : ℕ) : ℝ)) / 2) := by
          intro i hi
          have hi_f := Finset.mem_erase.mp hi
          have hi_le : i.1 + 1 ≤ j := by
            have := (Finset.mem_filter.mp hi_f.2).2
            have hne : i.1 ≠ j := fun h ↦ hi_f.1 (Fin.ext h)
            omega
          have hfun : factor M i =
              if i.1 + 1 = 1 then (fun _ : ℕ ↦ (1 : ℝ)) else fun c : ℕ ↦ (2 : ℝ) ^ (-(c : ℝ)) := by
            ext c; dsimp only [factor]; rw [ite_eq_right (by omega), ite_eq_left hi_le]
            split_ifs <;> rfl
          by_cases h1 : i.1 + 1 = 1
          · rw [hfun, ite_eq_left h1, ite_eq_left h1, integral_one_poissonMeasure]
            simp
          · rw [hfun, ite_eq_right h1, ite_eq_right h1, integral_two_rpow_neg_poissonMeasure,
              hr_coe _ (by omega)]
        rw [Finset.prod_congr rfl hterm_r]
        have hbij : (∏ i ∈ (Finset.univ.filter
              (fun i : Fin (j + 1 + M) ↦ i.1 + 1 ≤ j + 1)).erase ⟨j, by omega⟩,
              Real.exp (-(if i.1 + 1 = 1 then 0 else x ^ (i.1 + 1) / ((i.1 + 1 : ℕ) : ℝ)) / 2)) =
            ∏ k ∈ Finset.Icc 1 j,
              Real.exp (-(if k = 1 then 0 else x ^ k / (k : ℝ)) / 2) :=
          Finset.prod_bij (fun i _ ↦ i.1 + 1)
            (fun i hi ↦ by
              have hi_f := Finset.mem_erase.mp hi
              have := (Finset.mem_filter.mp hi_f.2).2
              have hne : i.1 ≠ j := fun h ↦ hi_f.1 (Fin.ext h)
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun _ _ _ _ h ↦ Fin.ext (by omega))
            (fun k hk ↦ ⟨⟨k - 1, by have := (Finset.mem_Icc.mp hk).2; omega⟩,
              Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by
                  have := Finset.mem_Icc.mp hk; dsimp; omega),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have := Finset.mem_Icc.mp hk; dsimp; omega⟩⟩,
              by have := (Finset.mem_Icc.mp hk).1; dsimp; omega⟩)
            (fun _ _ ↦ rfl)
        rw [hbij, ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
        congr 2
        have h1mem : (1 : ℕ) ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hj0⟩
        rw [← Finset.add_sum_erase _ _ h1mem, ite_eq_left rfl, zero_add]
        have heq : ∑ k ∈ (Finset.Icc 1 j).erase 1, (if k = 1 then 0 else x ^ k / (k : ℝ)) =
            ∑ k ∈ (Finset.Icc 1 j).erase 1, x ^ k / (k : ℝ) :=
          Finset.sum_congr rfl fun k hk ↦ ite_eq_right (Finset.mem_erase.mp hk).1
        rw [heq]
        have hl := Finset.add_sum_erase (Finset.Icc 1 j) (fun k ↦ x ^ k / (k : ℝ)) h1mem
        rw [← lambdaPartial_def] at hl
        simp only [pow_one, Nat.cast_one, div_one] at hl
        linarith
      rw [hlast, hrest, mul_right_comm, ← Real.exp_add, lambdaPartial_succ]
      congr 1; congr 1; ring
  have hlim_rhs : Tendsto (fun M : ℕ ↦
      (if j = 0 then (1 - Real.exp (-x))
       else Real.exp (x / 2 - lambdaPartial (j + 1) x / 2) *
         (1 - Real.exp (-x ^ (j + 1) / (2 * ((j + 1 : ℕ) : ℝ))))) *
      Real.exp (-(lambdaPartial (j + 1 + M) x - lambdaPartial (j + 1) x))) atTop
      (𝓝 ((if j = 0 then (1 - Real.exp (-x))
       else Real.exp (x / 2 - lambdaPartial (j + 1) x / 2) *
         (1 - Real.exp (-x ^ (j + 1) / (2 * ((j + 1 : ℕ) : ℝ))))) *
      Real.exp (-(lambdaInf x - lambdaPartial (j + 1) x)))) := by
    have hlam : Tendsto (fun M : ℕ ↦ lambdaPartial (j + 1 + M) x) atTop (𝓝 (lambdaInf x)) :=
      (tendsto_lambdaPartial (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)).comp
        ((tendsto_add_atTop_nat (j + 1)).congr fun M ↦ add_comm M (j + 1))
    exact tendsto_const_nhds.mul
      (Real.continuous_exp.continuousAt.tendsto.comp (hlam.sub_const _).neg)
  have hlim_eq := tendsto_nhds_unique hF_dom (hlim_rhs.congr fun M ↦ (hprod_eval M).symm)
  rw [hset_eq, hlim_eq]
  by_cases hj0 : j = 0
  · subst hj0
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hexp_inf : Real.exp (-lambdaInf x) = 1 - x := by
      rw [lambdaInf_def, neg_neg, Real.exp_log (sub_pos.mpr hx.2)]
    have hl1 : lambdaPartial 1 x = x := by simp [lambdaPartial_def]
    rw [hl1, neg_sub, sub_eq_add_neg x (lambdaInf x), Real.exp_add, hexp_inf]
    have hinv : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination -((1 - x) * hinv)
  · rw [ite_eq_right hj0, ite_eq_right hj0]
    rw [mul_right_comm (Real.exp (x / 2 - lambdaPartial (j + 1) x / 2)), ← Real.exp_add,
      ← Real.exp_add (x / 2)]
    congr 2; ring

/-- Set integral on `{L(Π_x) = 1}` under `geomPermMeasure x` (`x ∈ (0, 1)`):
$\mathbb{E}[2^{-c_{-1}(\Pi_x)} \mathbf{1}(L(\Pi_x) = 1)] = (1 - x)(e^x - 1)$. -/
theorem setIntegral_largestCycle_eq_one_geomPermMeasure {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ p in {p : Σ n : ℕ, Equiv.Perm (Fin n) | largestCycleLength p.2 = 1},
        (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ)) ∂geomPermMeasure x =
      (1 - x) * (Real.exp x - 1) := by
  simpa using setIntegral_largestCycle_succ_aux 0 hx

/-- Set integral on `{L(Π_x) = j + 1}` for `j ≥ 1` under `geomPermMeasure x` (`x ∈ (0, 1)`). -/
theorem setIntegral_largestCycle_eq_succ_geomPermMeasure {j : ℕ} (hj : 1 ≤ j)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ p in {p : Σ n : ℕ, Equiv.Perm (Fin n) | largestCycleLength p.2 = j + 1},
        (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ)) ∂geomPermMeasure x =
      Real.exp (x / 2) *
        Real.exp (-(∑' k : ℕ, x ^ (j + 2 + k) / ((j + 2 + k : ℕ) : ℝ)) -
          lambdaPartial (j + 1) x / 2) *
        (1 - Real.exp (-x ^ (j + 1) / (2 * ((j + 1 : ℕ) : ℝ)))) := by
  have haux := setIntegral_largestCycle_succ_aux j hx
  rw [ite_eq_right (by omega : j ≠ 0)] at haux
  rw [haux, ← lambdaInf_sub_lambdaPartial (j + 1) (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)]

/-- Equation `\label{express}` (`main.tex` L534, repaired for $j = 1$): for $m \ge 1$ and
$x \in (0, 1)$,
$\mathbb{E}[L(\Pi_x)^m 2^{-c_{-1}(\Pi_x)}] = (1 - x)(e^{x / 2} - 1) +
  \sum_{j \ge 1} j^m e^{x / 2} \exp(-\sum_{k > j} x^k / k - \lambda_j(x) / 2)(1 - e^{-x^j / (2j)})$.
-/
theorem integral_largestCycleLength_pow_mul_geomPermMeasure_eq_express {m : ℕ} (hm : 1 ≤ m)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ p, ((largestCycleLength p.2 : ℝ) ^ m) * (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ))
        ∂geomPermMeasure x =
      (1 - x) * (Real.exp (x / 2) - 1) +
        ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ m * Real.exp (x / 2) *
          Real.exp (-(∑' k : ℕ, x ^ (j + 2 + k) / ((j + 2 + k : ℕ) : ℝ)) -
            lambdaPartial (j + 1) x / 2) *
          (1 - Real.exp (-x ^ (j + 1) / (2 * ((j + 1 : ℕ) : ℝ)))) := by
  let f : (Σ n : ℕ, Equiv.Perm (Fin n)) → ℝ := fun p ↦
    ((largestCycleLength p.2 : ℝ) ^ m) * (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ))
  let S : ℕ → Set (Σ n : ℕ, Equiv.Perm (Fin n)) := fun j ↦ {p | largestCycleLength p.2 = j + 1}
  have hS_meas : ∀ j, MeasurableSet (S j) := fun _ ↦
    measurable_sigma_of_perm _ (measurableSet_singleton _)
  have hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j) := fun i j hij ↦ by
    dsimp only; rw [Set.disjoint_left]
    intro p hi hj; apply hij; have := hi.symm.trans hj; omega
  have hint := integrable_largestCycleLength_pow_mul_geomPermMeasure m hx
  have hcompl : ∫ p, f p ∂geomPermMeasure x = ∫ p in ⋃ j : ℕ, S j, f p ∂geomPermMeasure x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_).symm
    have hL0 : largestCycleLength p.2 = 0 := by
      by_contra hne
      exact hp (Set.mem_iUnion.mpr ⟨largestCycleLength p.2 - 1, by
        change largestCycleLength p.2 = largestCycleLength p.2 - 1 + 1; omega⟩)
    dsimp only [f]; rw [hL0, Nat.cast_zero, zero_pow (by omega : m ≠ 0), zero_mul]
  have hhas : HasSum (fun j : ℕ ↦ ∫ p in S j, f p ∂geomPermMeasure x)
      (∫ p, f p ∂geomPermMeasure x) := by
    rw [hcompl]
    exact hasSum_integral_iUnion hS_meas hS_disj hint.integrableOn
  let term : ℕ → ℝ := fun j ↦
    ((j + 1 : ℕ) : ℝ) ^ m * Real.exp (x / 2) *
      Real.exp (-(∑' k : ℕ, x ^ (j + 2 + k) / ((j + 2 + k : ℕ) : ℝ)) -
        lambdaPartial (j + 1) x / 2) *
      (1 - Real.exp (-x ^ (j + 1) / (2 * ((j + 1 : ℕ) : ℝ))))
  have hpiece : ∀ j : ℕ, ∫ p in S j, f p ∂geomPermMeasure x =
      ((j + 1 : ℕ) : ℝ) ^ m *
        ∫ p in S j, (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ)) ∂geomPermMeasure x := fun j ↦ by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (hS_meas j) fun p hp ↦ ?_
    dsimp only [f, S] at hp ⊢; rw [hp]
  have hsucc : ∀ j : ℕ, ∫ p in S (j + 1), f p ∂geomPermMeasure x = term (j + 1) := fun j ↦ by
    rw [hpiece (j + 1), setIntegral_largestCycle_eq_succ_geomPermMeasure (Nat.succ_pos j) hx]
    dsimp only [term]; ring
  have hzero : ∫ p in S 0, f p ∂geomPermMeasure x =
      (1 - x) * (Real.exp (x / 2) - 1) + term 0 := by
    rw [hpiece 0, setIntegral_largestCycle_eq_one_geomPermMeasure hx]
    have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    have hlam0 : (∑' k : ℕ, x ^ (0 + 2 + k) / ((0 + 2 + k : ℕ) : ℝ)) =
        lambdaInf x - lambdaPartial 1 x := (lambdaInf_sub_lambdaPartial 1 hx_abs).symm
    have hl1 : lambdaPartial 1 x = x := by simp [lambdaPartial_def]
    have hexp_inf : Real.exp (-lambdaInf x) = 1 - x := by
      rw [lambdaInf_def, neg_neg, Real.exp_log (sub_pos.mpr hx.2)]
    dsimp only [term]
    rw [hlam0, hl1, show -(lambdaInf x - x) - x / 2 = -lambdaInf x + x / 2 by ring, Real.exp_add,
      hexp_inf]
    simp only [Nat.cast_one, one_pow, one_mul, pow_one, mul_one, zero_add]
    have hsq : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
      rw [← Real.exp_add, show x / 2 + x / 2 = x by ring]
    have hinv : Real.exp (x / 2) * Real.exp (-x / 2) = 1 := by
      rw [← Real.exp_add, show x / 2 + -x / 2 = 0 by ring, Real.exp_zero]
    rw [show Real.exp (x / 2) * ((1 - x) * Real.exp (x / 2)) * (1 - Real.exp (-x / 2)) =
        (1 - x) * (Real.exp (x / 2) * Real.exp (x / 2)) -
          (1 - x) * Real.exp (x / 2) * (Real.exp (x / 2) * Real.exp (-x / 2)) by ring,
      hsq, hinv]
    ring
  have hsum_term : Summable term := by
    rw [← summable_nat_add_iff 1]
    exact (hhas.summable.comp_injective Nat.succ_injective).congr fun j ↦ hsucc j
  rw [← hhas.tsum_eq, hhas.summable.tsum_eq_zero_add, hzero, hsum_term.tsum_eq_zero_add]
  simp_rw [hsucc]; ring

private lemma tsum_express_to_express2_factor (j : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Real.exp (x / 2) *
        Real.exp (-(∑' k : ℕ, x ^ (j + 2 + k) / ((j + 2 + k : ℕ) : ℝ)) -
          lambdaPartial (j + 1) x / 2) *
        (1 - Real.exp (-x ^ (j + 1) / (2 * ((j + 1 : ℕ) : ℝ)))) =
      (Real.exp (x / 2) * Real.sqrt (1 - x) / 2) *
        ∫ y in lambdaPartial j x..lambdaPartial (j + 1) x, Real.exp (-(lambdaInf x - y) / 2) := by
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hint_eq : ∫ y in lambdaPartial j x..lambdaPartial (j + 1) x,
        Real.exp (-(lambdaInf x - y) / 2) =
      2 * Real.exp (-(lambdaInf x - lambdaPartial (j + 1) x) / 2) -
        2 * Real.exp (-(lambdaInf x - lambdaPartial j x) / 2) := by
    have hderiv : ∀ y ∈ Set.uIcc (lambdaPartial j x) (lambdaPartial (j + 1) x),
        HasDerivAt (fun t : ℝ ↦ 2 * Real.exp (-(lambdaInf x - t) / 2))
          (Real.exp (-(lambdaInf x - y) / 2)) y := fun y _ ↦ by
      have hi : HasDerivAt (fun t : ℝ ↦ -(lambdaInf x - t) / 2) (1 / 2) y := by
        simpa using ((hasDerivAt_const y (lambdaInf x)).sub (hasDerivAt_id y)).neg.div_const 2
      exact (hi.exp.const_mul 2).congr_deriv (by ring)
    have hcont : Continuous fun t : ℝ ↦ Real.exp (-(lambdaInf x - t) / 2) := by fun_prop
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
  have hsqrt : Real.sqrt (1 - x) = Real.exp (-lambdaInf x / 2) := by
    rw [Real.sqrt_eq_iff_eq_sq (sub_pos.mpr hx.2).le (Real.exp_pos _).le, sq, ← Real.exp_add,
      show -lambdaInf x / 2 + -lambdaInf x / 2 = -lambdaInf x by ring, lambdaInf_def, neg_neg,
      Real.exp_log (sub_pos.mpr hx.2)]
  rw [hint_eq, hsqrt, ← lambdaInf_sub_lambdaPartial (j + 1) hx_abs, lambdaPartial_succ]
  have h1 : Real.exp (-lambdaInf x / 2) *
        Real.exp (-(lambdaInf x - (lambdaPartial j x + x ^ (j + 1) / ((j + 1 : ℕ) : ℝ))) / 2) =
      Real.exp (-(lambdaInf x - (lambdaPartial j x + x ^ (j + 1) / ((j + 1 : ℕ) : ℝ))) -
        (lambdaPartial j x + x ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-lambdaInf x / 2) * Real.exp (-(lambdaInf x - lambdaPartial j x) / 2) =
      Real.exp (-(lambdaInf x - (lambdaPartial j x + x ^ (j + 1) / ((j + 1 : ℕ) : ℝ))) -
        (lambdaPartial j x + x ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) / 2) *
      Real.exp (-x ^ (j + 1) / (2 * ((j + 1 : ℕ) : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  calc Real.exp (x / 2) * Real.exp (-(lambdaInf x -
          (lambdaPartial j x + x ^ (j + 1) / ((j + 1 : ℕ) : ℝ))) -
          (lambdaPartial j x + x ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) / 2) *
        (1 - Real.exp (-x ^ (j + 1) / (2 * ((j + 1 : ℕ) : ℝ))))
    _ = Real.exp (x / 2) * (Real.exp (-lambdaInf x / 2) *
          Real.exp (-(lambdaInf x - (lambdaPartial j x + x ^ (j + 1) / ((j + 1 : ℕ) : ℝ))) / 2) -
        Real.exp (-lambdaInf x / 2) * Real.exp (-(lambdaInf x - lambdaPartial j x) / 2)) := by
        rw [h1, h2]; ring
    _ = (Real.exp (x / 2) * Real.exp (-lambdaInf x / 2) / 2) *
        (2 * Real.exp (-(lambdaInf x - (lambdaPartial j x + x ^ (j + 1) / ((j + 1 : ℕ) : ℝ))) / 2) -
          2 * Real.exp (-(lambdaInf x - lambdaPartial j x) / 2)) := by ring

/-- Equation `\label{express2}` (`main.tex` L540, with the repaired $j = 1$ remainder):
for $m \ge 1$ and $x \in (0, 1)$,
$\mathbb{E}[L(\Pi_x)^m 2^{-c_{-1}(\Pi_x)}] = (1 - x)(e^{x/2} - 1) +
  \frac{e^{x/2}\sqrt{1 - x}}{2} \sum_{j \ge 1} j^m \int_{\lambda_{j-1}(x)}^{\lambda_j(x)}
    e^{-(\lambda_\infty(x) - y)/2} \, dy$. -/
theorem integral_largestCycleLength_pow_mul_geomPermMeasure_eq_express2 {m : ℕ} (hm : 1 ≤ m)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ p, ((largestCycleLength p.2 : ℝ) ^ m) * (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ))
        ∂geomPermMeasure x =
      (1 - x) * (Real.exp (x / 2) - 1) +
        (Real.exp (x / 2) * Real.sqrt (1 - x) / 2) *
          ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ m *
            ∫ y in lambdaPartial j x..lambdaPartial (j + 1) x,
              Real.exp (-(lambdaInf x - y) / 2) := by
  rw [integral_largestCycleLength_pow_mul_geomPermMeasure_eq_express hm hx, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun j ↦ ?_
  calc ((j + 1 : ℕ) : ℝ) ^ m * Real.exp (x / 2) *
        Real.exp (-(∑' k : ℕ, x ^ (j + 2 + k) / ((j + 2 + k : ℕ) : ℝ)) -
          lambdaPartial (j + 1) x / 2) *
        (1 - Real.exp (-x ^ (j + 1) / (2 * ((j + 1 : ℕ) : ℝ))))
    _ = ((j + 1 : ℕ) : ℝ) ^ m * (Real.exp (x / 2) *
          Real.exp (-(∑' k : ℕ, x ^ (j + 2 + k) / ((j + 2 + k : ℕ) : ℝ)) -
            lambdaPartial (j + 1) x / 2) *
          (1 - Real.exp (-x ^ (j + 1) / (2 * ((j + 1 : ℕ) : ℝ))))) := by ring
    _ = ((j + 1 : ℕ) : ℝ) ^ m * ((Real.exp (x / 2) * Real.sqrt (1 - x) / 2) *
          ∫ y in lambdaPartial j x..lambdaPartial (j + 1) x,
            Real.exp (-(lambdaInf x - y) / 2)) := by
        rw [tsum_express_to_express2_factor j hx]
    _ = _ := by ring

private lemma intervalIntegral_exp_lambda_eq_sheppLloydNode (j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ y in lambdaPartial j x..lambdaPartial (j + 1) x, Real.exp (-(lambdaInf x - y) / 2) =
      ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
        Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹ := by
  have hlhs : ∫ y in lambdaPartial j x..lambdaPartial (j + 1) x,
        Real.exp (-(lambdaInf x - y) / 2) =
      2 * Real.exp (-(lambdaInf x - lambdaPartial (j + 1) x) / 2) -
        2 * Real.exp (-(lambdaInf x - lambdaPartial j x) / 2) := by
    have hderiv : ∀ y ∈ Set.uIcc (lambdaPartial j x) (lambdaPartial (j + 1) x),
        HasDerivAt (fun t : ℝ ↦ 2 * Real.exp (-(lambdaInf x - t) / 2))
          (Real.exp (-(lambdaInf x - y) / 2)) y := fun y _ ↦ by
      have hi : HasDerivAt (fun t : ℝ ↦ -(lambdaInf x - t) / 2) (1 / 2) y := by
        simpa using ((hasDerivAt_const y (lambdaInf x)).sub (hasDerivAt_id y)).neg.div_const 2
      exact (hi.exp.const_mul 2).congr_deriv (by ring)
    have hcont : Continuous fun t : ℝ ↦ Real.exp (-(lambdaInf x - t) / 2) := by fun_prop
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
  have hlt : sheppLloydNode j x < sheppLloydNode (j + 1) x := sheppLloydNode_lt_succ hx
  have hpos : 0 < sheppLloydNode j x := sheppLloydNode_pos hx
  have hderiv_v : ∀ v ∈ Set.uIcc (sheppLloydNode j x) (sheppLloydNode (j + 1) x),
      HasDerivAt (fun t : ℝ ↦ 2 * Real.exp (-expIntegralE1 t / 2))
        (Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹) v := fun v hv ↦ by
    rw [Set.uIcc_of_le hlt.le] at hv
    have hv_pos : 0 < v := hpos.trans_le hv.1
    have hf := (hasDerivAt_expIntegralE1 hv_pos).neg.div_const 2
    refine (hf.exp.const_mul 2).congr_deriv ?_
    simp only [Pi.neg_apply]
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  have hcont_v : ContinuousOn (fun v : ℝ ↦ Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹)
      (Set.uIcc (sheppLloydNode j x) (sheppLloydNode (j + 1) x)) := by
    rw [Set.uIcc_of_le hlt.le]
    have hcont_f : ContinuousOn expIntegralE1
        (Set.Icc (sheppLloydNode j x) (sheppLloydNode (j + 1) x)) := fun v hv ↦
      (hasDerivAt_expIntegralE1 (hpos.trans_le hv.1)).continuousAt.continuousWithinAt
    refine ((hcont_f.neg.div_const 2 |>.sub continuousOn_id).rexp).mul ?_
    exact continuousOn_inv₀.mono fun v hv ↦ (hpos.trans_le (Set.mem_Icc.mp hv).1).ne'
  have hrhs := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_v hcont_v.intervalIntegrable
  rw [hlhs, hrhs, expIntegralE1_sheppLloydNode hx, expIntegralE1_sheppLloydNode hx]

/-- Equation `\label{express3}` (`main.tex` L555, with the repaired $j = 1$ remainder):
for $m \ge 1$ and $x \in (0, 1)$,
$\mathbb{E}[L(\Pi_x)^m 2^{-c_{-1}(\Pi_x)}] = (1 - x)(e^{x/2} - 1) +
  \frac{e^{x/2}\sqrt{1 - x}}{2} \sum_{j \ge 1} j^m \int_{u_{j-1}(x)}^{u_j(x)}
    e^{-f(v)/2 - v} v^{-1} \, dv$. -/
theorem integral_largestCycleLength_pow_mul_geomPermMeasure_eq_express3 {m : ℕ} (hm : 1 ≤ m)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ p, ((largestCycleLength p.2 : ℝ) ^ m) * (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ))
        ∂geomPermMeasure x =
      (1 - x) * (Real.exp (x / 2) - 1) +
        (Real.exp (x / 2) * Real.sqrt (1 - x) / 2) *
          ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ m *
            ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
              Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹ := by
  rw [integral_largestCycleLength_pow_mul_geomPermMeasure_eq_express2 hm hx]
  congr 2
  refine tsum_congr fun j ↦ ?_
  rw [intervalIntegral_exp_lambda_eq_sheppLloydNode j hx]

end PoissonizedFormula

/-! ### 4. Shepp–Lloyd Squeeze Bounds and Tauberian Moment Convergence -/

section SqueezeAndTauberian

/-- Squeeze bounds (`main.tex` L563, with the repaired $j = 1$ remainder): for $m \ge 1$ and
$x \in (0, 1)$, letting
$R_m(x) := (-\log x)^m (1 - x)^{1/2} (e^{x/2} - 1) \ge 0$, we have
$S_L(x) \le (-\log x)^m (1 - x)^{-1/2} \mathbb{E}[L(\Pi_x)^m 2^{-c_{-1}(\Pi_x)}] - R_m(x)
\le S_U(x)$ and hence $S_L(x) \le (-\log x)^m (1 - x)^{-1/2}
\mathbb{E}[L(\Pi_x)^m 2^{-c_{-1}(\Pi_x)}] \le S_U(x) + R_m(x)$. -/
theorem sheppLloyd_squeeze_bounds {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let val : ℝ := (-Real.log x) ^ m * (1 - x) ^ (-(1 / 2 : ℝ)) *
      ∫ p, ((largestCycleLength p.2 : ℝ) ^ m) * (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ))
        ∂geomPermMeasure x
    let rem : ℝ := (-Real.log x) ^ m * (1 - x) ^ (1 / 2 : ℝ) * (Real.exp (x / 2) - 1)
    sheppLloydLower m x ≤ val - rem ∧ val - rem ≤ sheppLloydUpper m x ∧
      sheppLloydLower m x ≤ val ∧ val ≤ sheppLloydUpper m x + rem := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hlog : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx.1 hx.2)
  have hrem_nn : 0 ≤ (-Real.log x) ^ m * (1 - x) ^ (1 / 2 : ℝ) * (Real.exp (x / 2) - 1) :=
    mul_nonneg (mul_nonneg (pow_nonneg hlog.le m) (Real.rpow_nonneg h1x.le _))
      (sub_nonneg.mpr (Real.one_le_exp (by linarith [hx.1])))
  have hexp3 := integral_largestCycleLength_pow_mul_geomPermMeasure_eq_express3 hm hx
  have hsqrt_cancel : (1 - x) ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 - x) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add h1x, neg_add_cancel, Real.rpow_zero]
  have h1x_pow : (1 - x) ^ (-(1 / 2 : ℝ)) * (1 - x) = (1 - x) ^ (1 / 2 : ℝ) := by
    calc (1 - x) ^ (-(1 / 2 : ℝ)) * (1 - x)
      _ = (1 - x) ^ (-(1 / 2 : ℝ)) * (1 - x) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (1 - x) ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add h1x _ _).symm
      _ = (1 - x) ^ (1 / 2 : ℝ) := by norm_num
  have hdiff_eq : (-Real.log x) ^ m * (1 - x) ^ (-(1 / 2 : ℝ)) *
        (∫ p, ((largestCycleLength p.2 : ℝ) ^ m) * (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ))
          ∂geomPermMeasure x) -
        (-Real.log x) ^ m * (1 - x) ^ (1 / 2 : ℝ) * (Real.exp (x / 2) - 1) =
      (Real.exp (x / 2) / 2) * ∑' j : ℕ,
        (((j + 1 : ℕ) : ℝ) * (-Real.log x)) ^ m *
          ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
            Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹ := by
    rw [hexp3, mul_add, ← tsum_mul_left]
    have hrem_eq : (-Real.log x) ^ m * (1 - x) ^ (-(1 / 2 : ℝ)) *
          ((1 - x) * (Real.exp (x / 2) - 1)) =
        (-Real.log x) ^ m * (1 - x) ^ (1 / 2 : ℝ) * (Real.exp (x / 2) - 1) := by
      calc (-Real.log x) ^ m * (1 - x) ^ (-(1 / 2 : ℝ)) * ((1 - x) * (Real.exp (x / 2) - 1))
        _ = (-Real.log x) ^ m * ((1 - x) ^ (-(1 / 2 : ℝ)) * (1 - x)) *
            (Real.exp (x / 2) - 1) := by ring
        _ = _ := by rw [h1x_pow]
    rw [hrem_eq, add_sub_cancel_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    calc (-Real.log x) ^ m * (1 - x) ^ (-(1 / 2 : ℝ)) *
          (Real.exp (x / 2) * Real.sqrt (1 - x) / 2 *
            (((j + 1 : ℕ) : ℝ) ^ m * ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
              Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹))
      _ = (Real.exp (x / 2) / 2) * ((1 - x) ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 - x)) *
            ((((j + 1 : ℕ) : ℝ) * (-Real.log x)) ^ m *
              ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
                Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹) := by rw [mul_pow]; ring
      _ = _ := by rw [hsqrt_cancel, mul_one]
  have hmid_summ : Summable (fun j : ℕ ↦
      (((j + 1 : ℕ) : ℝ) * (-Real.log x)) ^ m *
        ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
          Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹) := by
    refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (by positivity)
      (sheppLloydPieceIntegral_nonneg j hx)) (fun j ↦ ?_) (summable_sheppLloydUpper hm hx)
    have hhi := (sheppLloydNode_le_node_succ (j := j) hx).2
    rw [show -((j + 1 : ℕ) : ℝ) * Real.log x =
      ((j + 1 : ℕ) : ℝ) * (-Real.log x) by ring] at hhi
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hhi m)
      (sheppLloydPieceIntegral_nonneg j hx)
  have hlo_le : sheppLloydLower m x ≤
      (Real.exp (x / 2) / 2) * ∑' j : ℕ,
        (((j + 1 : ℕ) : ℝ) * (-Real.log x)) ^ m *
          ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
            Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹ := by
    rw [sheppLloydLower_def]
    refine mul_le_mul_of_nonneg_left (hasSum_le (fun j ↦ ?_)
      (summable_sheppLloydLower hm hx).hasSum hmid_summ.hasSum) (by positivity)
    have hle := (sheppLloydNode_le_node_succ (j := j) hx).1
    rw [show -((j + 1 : ℕ) : ℝ) * Real.log x =
      ((j + 1 : ℕ) : ℝ) * (-Real.log x) by ring] at hle
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sheppLloydNode_pos hx).le hle m) (sheppLloydPieceIntegral_nonneg j hx)
  have hle_hi : (Real.exp (x / 2) / 2) * ∑' j : ℕ,
        (((j + 1 : ℕ) : ℝ) * (-Real.log x)) ^ m *
          ∫ v in sheppLloydNode j x..sheppLloydNode (j + 1) x,
            Real.exp (-expIntegralE1 v / 2 - v) * v⁻¹ ≤
      sheppLloydUpper m x := by
    rw [sheppLloydUpper_def]
    refine mul_le_mul_of_nonneg_left (hasSum_le (fun j ↦ ?_) hmid_summ.hasSum
      (summable_sheppLloydUpper hm hx).hasSum) (by positivity)
    have hhi := (sheppLloydNode_le_node_succ (j := j) hx).2
    rw [show -((j + 1 : ℕ) : ℝ) * Real.log x =
      ((j + 1 : ℕ) : ℝ) * (-Real.log x) by ring] at hhi
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hhi m)
      (sheppLloydPieceIntegral_nonneg j hx)
  dsimp only
  rw [hdiff_eq]
  refine ⟨hlo_le, hle_hi, by linarith, by linarith⟩

/-- Main Poissonized asymptotic (`main.tex` L575): for $m \ge 1$,
$(-\log x)^m (1 - x)^{-1/2} \mathbb{E}[L(\Pi_x)^m 2^{-c_{-1}(\Pi_x)}] \to \gamma_m$
as $x \to 1^-$. -/
theorem tendsto_neg_log_pow_mul_integral_geomPermMeasure {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun x : ℝ ↦ (-Real.log x) ^ m * (1 - x) ^ (-(1 / 2 : ℝ)) *
        ∫ p, ((largestCycleLength p.2 : ℝ) ^ m) * (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ))
          ∂geomPermMeasure x)
      (𝓝[<] (1 : ℝ)) (𝓝 (sheppLloydGamma m)) := by
  have hIoo : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 :=
    mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one, fun _ hr ↦ ⟨hr.1, hr.2⟩⟩
  have hS_L : Tendsto (sheppLloydLower m) (𝓝[<] (1 : ℝ)) (𝓝 (sheppLloydGamma m)) := by
    have hgap := tendsto_sheppLloydUpper_sub_sheppLloydLower hm
    have hmid := tendsto_sheppLloydMid m
    have hsub : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ),
        sheppLloydMid m x - (sheppLloydUpper m x - sheppLloydLower m x) ≤ sheppLloydLower m x ∧
          sheppLloydLower m x ≤ sheppLloydMid m x :=
      hIoo.mono fun x hx ↦
        ⟨by linarith [sheppLloydMid_le_sheppLloydUpper hm hx],
          sheppLloydLower_le_sheppLloydMid hm hx⟩
    have hlo_lim : Tendsto
        (fun x : ℝ ↦ sheppLloydMid m x - (sheppLloydUpper m x - sheppLloydLower m x))
        (𝓝[<] (1 : ℝ)) (𝓝 (sheppLloydGamma m)) := by
      simpa using hmid.sub hgap
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hmid
      (hsub.mono fun _ h ↦ h.1) (hsub.mono fun _ h ↦ h.2)
  have hS_U : Tendsto (sheppLloydUpper m) (𝓝[<] (1 : ℝ)) (𝓝 (sheppLloydGamma m)) := by
    simpa using hS_L.add (tendsto_sheppLloydUpper_sub_sheppLloydLower hm)
  have hrem_lim : Tendsto (fun x : ℝ ↦
        (-Real.log x) ^ m * (1 - x) ^ (1 / 2 : ℝ) * (Real.exp (x / 2) - 1))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (-Real.log x) ^ m) (𝓝[<] (1 : ℝ)) (𝓝 (0 ^ m)) :=
      (((Real.continuousAt_log one_ne_zero).tendsto.neg).mono_left nhdsWithin_le_nhds |>.congr
        fun _ ↦ rfl).pow m |>.trans (by simp [Real.log_one])
    have h2 : Tendsto (fun x : ℝ ↦ (1 - x) ^ (1 / 2 : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have h1x : Tendsto (fun x : ℝ ↦ (1 : ℝ) - x) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        have ht : Tendsto (fun x : ℝ ↦ (1 : ℝ) - x) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
          (continuous_const.sub continuous_id).tendsto 1
        simpa only [sub_self] using ht.mono_left nhdsWithin_le_nhds
      simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
        h1x.rpow_const (p := (1 / 2 : ℝ)) (Or.inr (by norm_num))
    have h3 : Tendsto (fun x : ℝ ↦ Real.exp (x / 2) - 1) (𝓝[<] (1 : ℝ))
        (𝓝 (Real.exp (1 / 2) - 1)) :=
      ((Real.continuous_exp.continuousAt.tendsto.comp
        ((continuous_id.div_const 2).tendsto 1)).sub_const 1).mono_left nhdsWithin_le_nhds
    have h123 := (h1.mul h2).mul h3
    simpa [zero_pow (by omega : m ≠ 0)] using h123
  have hS_U_rem : Tendsto (fun x : ℝ ↦ sheppLloydUpper m x +
      (-Real.log x) ^ m * (1 - x) ^ (1 / 2 : ℝ) * (Real.exp (x / 2) - 1))
      (𝓝[<] (1 : ℝ)) (𝓝 (sheppLloydGamma m)) := by
    simpa using hS_U.add hrem_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hS_L hS_U_rem
    (hIoo.mono fun x hx ↦ (sheppLloyd_squeeze_bounds hm hx).2.2.1)
    (hIoo.mono fun x hx ↦ (sheppLloyd_squeeze_bounds hm hx).2.2.2)

/-- Generating-function representation of the Poissonized moment (`main.tex` L577): for all
$m \in \mathbb{N}$ and $x \in (0, 1)$,
$\mathbb{E}[L(\Pi_x)^m 2^{-c_{-1}(\Pi_x)}] = (1 - x) \sum_{n \ge 0} \upsilon_{n,m} x^n$. -/
theorem integral_geomPermMeasure_largestCycleLength_pow_eq_tsum (m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ p, ((largestCycleLength p.2 : ℝ) ^ m) * (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ))
        ∂geomPermMeasure x =
      (1 - x) * ∑' n : ℕ, weightedLargestCycleMoment n m * x ^ n := by
  have hint := integrable_largestCycleLength_pow_mul_geomPermMeasure m hx
  have hmeas : Measurable (fun p : Σ n : ℕ, Equiv.Perm (Fin n) ↦
      ((largestCycleLength p.2 : ℝ) ^ m) * (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ))) :=
    measurable_sigma_of_perm _
  rw [geomPermMeasure_def] at hint ⊢
  rw [integral_sum_measure hint, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hw_nn : 0 ≤ (1 - x) * x ^ n := mul_nonneg (sub_nonneg.mpr hx.2.le) (pow_nonneg hx.1.le n)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hw_nn, smul_eq_mul,
    integral_map (measurable_sigmaMk_perm n).aemeasurable hmeas.aestronglyMeasurable,
    ← weightedLargestCycleMoment_def]
  ring

private lemma weightedLargestCycleMoment_zero {m : ℕ} (hm : 1 ≤ m) :
    weightedLargestCycleMoment 0 m = 0 := by
  rw [weightedLargestCycleMoment_def]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun π ↦ ?_)
  have hle := largestCycleLength_le π
  have h0 : largestCycleLength π = 0 := by omega
  dsimp only
  rw [h0, Nat.cast_zero, zero_pow (by omega : m ≠ 0), zero_mul, Pi.zero_apply]

private lemma summable_weightedLargestCycleMoment_mul_pow (m : ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ weightedLargestCycleMoment n m * x ^ n) := by
  have hdom : Summable (fun n : ℕ ↦ (n : ℝ) ^ m * |x| ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one m (by simpa [Real.norm_eq_abs] using hx)
  refine hdom.of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, weightedLargestCycleMoment_def]
  have hnn : 0 ≤ ∫ π, ((largestCycleLength π : ℝ) ^ m) *
      (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) ∂Equiv.Perm.uniformMeasure (Fin n) :=
    integral_nonneg fun π ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg _) m)
      (Real.rpow_pos_of_pos two_pos _).le
  have hle : ∫ π, ((largestCycleLength π : ℝ) ^ m) *
        (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      (n : ℝ) ^ m := by
    calc _ ≤ ∫ _π : Equiv.Perm (Fin n), (n : ℝ) ^ m ∂Equiv.Perm.uniformMeasure (Fin n) := by
          refine integral_mono (Equiv.Perm.integrable_uniformMeasure _)
            (Equiv.Perm.integrable_uniformMeasure _) fun π ↦ ?_
          have hL : (largestCycleLength π : ℝ) ^ m ≤ (n : ℝ) ^ m :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (largestCycleLength_le π)) m
          have h2 : (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (Nat.cast_nonneg _))
          exact (mul_le_of_le_one_right (pow_nonneg (Nat.cast_nonneg _) m) h2).trans hL
      _ = (n : ℝ) ^ m := by simp
  rw [abs_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg x) n)

private lemma summable_weightedLargestCycleMoment_diff_mul_pow (m : ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦
      (weightedLargestCycleMoment n m - weightedLargestCycleMoment (n - 1) m) * x ^ n) := by
  have hs1 := summable_weightedLargestCycleMoment_mul_pow m hx
  have hs2 : Summable (fun n : ℕ ↦ weightedLargestCycleMoment (n - 1) m * x ^ n) := by
    rw [← summable_nat_add_iff 1]
    refine (hs1.mul_left x).congr fun n ↦ ?_
    rw [Nat.add_sub_cancel, pow_succ']; ring
  exact (hs1.sub hs2).congr fun n ↦ by ring

private lemma tsum_weightedLargestCycleMoment_diff_mul_pow {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : |x| < 1) :
    ∑' n : ℕ, (weightedLargestCycleMoment n m - weightedLargestCycleMoment (n - 1) m) * x ^ n =
      (1 - x) * ∑' n : ℕ, weightedLargestCycleMoment n m * x ^ n := by
  have hs1 := summable_weightedLargestCycleMoment_mul_pow m hx
  have hs2 : Summable (fun n : ℕ ↦ weightedLargestCycleMoment (n - 1) m * x ^ n) := by
    rw [← summable_nat_add_iff 1]
    refine (hs1.mul_left x).congr fun n ↦ ?_
    rw [Nat.add_sub_cancel, pow_succ']; ring
  have hcongr : ∑' n : ℕ,
        (weightedLargestCycleMoment n m - weightedLargestCycleMoment (n - 1) m) * x ^ n =
      ∑' n : ℕ, (weightedLargestCycleMoment n m * x ^ n -
        weightedLargestCycleMoment (n - 1) m * x ^ n) := tsum_congr fun n ↦ by ring
  rw [hcongr, hs1.tsum_sub hs2, hs2.tsum_eq_zero_add, weightedLargestCycleMoment_zero hm,
    zero_mul, zero_add]
  have hshift : ∑' n : ℕ, weightedLargestCycleMoment (n + 1 - 1) m * x ^ (n + 1) =
      x * ∑' n : ℕ, weightedLargestCycleMoment n m * x ^ n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [Nat.add_sub_cancel, pow_succ']; ring
  rw [hshift]
  ring

private lemma tendsto_one_sub_div_neg_log :
    Tendsto (fun x : ℝ ↦ (1 - x) / (-Real.log x)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hsl : Tendsto (slope Real.log 1) (𝓝[≠] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa using (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_log one_ne_zero))
  have hsl_inv : Tendsto (fun x : ℝ ↦ (slope Real.log 1 x)⁻¹) (𝓝[≠] (1 : ℝ)) (𝓝 1) := by
    simpa using hsl.inv₀ one_ne_zero
  refine (hsl_inv.mono_left (nhdsWithin_mono 1 fun _ h ↦ ne_of_lt h)).congr' ?_
  have hIoo : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 :=
    mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one, fun _ hr ↦ ⟨hr.1, hr.2⟩⟩
  filter_upwards [hIoo] with x hx
  rw [slope_def_field, Real.log_one, sub_zero, inv_div]
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
  have hx1 : x - 1 = -(1 - x) := by ring
  rw [hx1, div_neg, neg_div]

/-- Power-series Tauberian boundary limit (`main.tex` L577): for $m \ge 1$,
$\lim_{x \to 1^-} (1 - x)^{m - 1/2} \sum_{n \ge 0} (\upsilon_{n,m} - \upsilon_{n-1,m}) x^n
= \gamma_m$. -/
theorem tendsto_one_sub_rpow_mul_tsum_weightedLargestCycleMoment_diff {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun x : ℝ ↦ (1 - x) ^ ((m : ℝ) - 1 / 2) *
        ∑' n : ℕ, (weightedLargestCycleMoment n m - weightedLargestCycleMoment (n - 1) m) * x ^ n)
      (𝓝[<] (1 : ℝ)) (𝓝 (sheppLloydGamma m)) := by
  have hIoo : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 :=
    mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one, fun _ hr ↦ ⟨hr.1, hr.2⟩⟩
  have hratio : Tendsto (fun x : ℝ ↦ ((1 - x) / (-Real.log x)) ^ m) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa using tendsto_one_sub_div_neg_log.pow m
  have hprod := hratio.mul (tendsto_neg_log_pow_mul_integral_geomPermMeasure hm)
  rw [one_mul] at hprod
  refine hprod.congr' (hIoo.mono fun x hx ↦ ?_)
  have hlog_ne : -Real.log x ≠ 0 := (neg_pos.mpr (Real.log_neg hx.1 hx.2)).ne'
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  rw [integral_geomPermMeasure_largestCycleLength_pow_eq_tsum m hx,
    ← tsum_weightedLargestCycleMoment_diff_mul_pow hm (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)]
  have hrpow : (1 - x) ^ ((m : ℝ) - 1 / 2) = (1 - x) ^ m * (1 - x) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast (1 - x) m, ← Real.rpow_add h1x]; congr 1
  dsimp only
  rw [hrpow, div_pow]
  field_simp [pow_ne_zero m hlog_ne]

private lemma sum_Iic_weightedLargestCycleMoment_diff {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ k ∈ Finset.Iic n,
      (weightedLargestCycleMoment k m - weightedLargestCycleMoment (k - 1) m) =
      weightedLargestCycleMoment n m := by
  induction n with
  | zero =>
    rw [show Finset.Iic (0 : ℕ) = {0} by ext j; simp, Finset.sum_singleton,
      weightedLargestCycleMoment_zero hm, sub_self]
  | succ k ih =>
    have hIic : Finset.Iic (k + 1) = insert (k + 1) (Finset.Iic k) := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    rw [hIic, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring

/-- Section 3 Tauberian asymptotic (`main.tex` L581): for every $m \ge 1$,
$\upsilon_{n,m} / n^{m - 1/2} \to \gamma_m / \Gamma(m + 1/2)$ as $n \to \infty$. -/
theorem tendsto_weightedLargestCycleMoment_div_rpow {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ weightedLargestCycleMoment n m / (n : ℝ) ^ ((m : ℝ) - 1 / 2))
      atTop (𝓝 (sheppLloydGamma m / Real.Gamma ((m : ℝ) + 1 / 2))) := by
  let a : ℕ → ℝ := fun n ↦ weightedLargestCycleMoment n m - weightedLargestCycleMoment (n - 1) m
  let ρ : ℝ := (m : ℝ) - 1 / 2
  have hρ : 0 < ρ := by
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    dsimp [ρ]; linarith
  obtain ⟨C, _, hC⟩ := exists_bound_weightedLargestCycleMoment_diff hm
  have ha_ge : ∀ n : ℕ, 1 ≤ n → -C * (n : ℝ) ^ (ρ - 1) ≤ a n := fun n hn ↦ by
    dsimp only [a, ρ]
    rw [show (m : ℝ) - 1 / 2 - 1 = (m : ℝ) - 3 / 2 by ring]
    exact hC n hn
  have hsum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n) := fun r hr ↦
    summable_weightedLargestCycleMoment_diff_mul_pow m (abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩)
  have hlim : Tendsto (fun r : ℝ ↦ (∑' n : ℕ, a n * r ^ n) / (1 - r) ^ (-ρ))
      (𝓝[<] (1 : ℝ)) (𝓝 (sheppLloydGamma m)) := by
    refine (tendsto_one_sub_rpow_mul_tsum_weightedLargestCycleMoment_diff hm).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1)
    dsimp only [a, ρ]
    rw [Real.rpow_neg (sub_pos.mpr hr).le, div_inv_eq_mul, mul_comm]
  have htaub := Asymptotics.tendsto_sum_Iic_div_rpow_of_tendsto_powerSeries_ge hρ ha_ge hsum hlim
  have hG : ρ + 1 = (m : ℝ) + 1 / 2 := by dsimp [ρ]; ring
  rw [hG] at htaub
  exact htaub.congr fun n ↦ by rw [sum_Iic_weightedLargestCycleMoment_diff hm n]

/-- **Main Theorem of Section 3** (`main.tex` L510–513, with the repaired $\sqrt{\pi}$ prefactor):
for $\mathcal{A}_n \sim \mathrm{Uniform}(\mathcal{M}(n, 2))$ and every $m \ge 1$,
$\lim_{n \to \infty} \mathbb{E}[(L(\mathcal{A}_n) / n)^m]
= \frac{\sqrt{\pi}}{2 \Gamma(m + 1/2)} \int_0^\infty e^{-f(u)/2 - u} u^{m-1} \, du$. -/
theorem tendsto_integral_largestComponentSize_div_pow {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦
        ∫ A, ((MagicSquare.largestComponentSize A : ℝ) / (n : ℝ)) ^ m
          ∂MagicSquare.uniformMagicSquare n 2)
      atTop
      (𝓝 ((Real.sqrt Real.pi / (2 * Real.Gamma ((m : ℝ) + 1 / 2))) *
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-expIntegralE1 u / 2 - u) * u ^ (m - 1))) := by
  have hbeta_inv : Tendsto (fun n : ℕ ↦ (Real.sqrt n * magicSquareBeta n)⁻¹) atTop
      (𝓝 (Real.sqrt (Real.exp 1 / Real.pi))⁻¹) :=
    tendsto_sqrt_mul_magicSquareBeta.inv₀
      (Real.sqrt_pos.mpr (div_pos (Real.exp_pos 1) Real.pi_pos)).ne'
  have hprod := hbeta_inv.mul (tendsto_weightedLargestCycleMoment_div_rpow hm)
  have hlim_eq : (Real.sqrt (Real.exp 1 / Real.pi))⁻¹ *
        (sheppLloydGamma m / Real.Gamma ((m : ℝ) + 1 / 2)) =
      (Real.sqrt Real.pi / (2 * Real.Gamma ((m : ℝ) + 1 / 2))) *
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-expIntegralE1 u / 2 - u) * u ^ (m - 1) := by
    rw [sheppLloydGamma_def, Real.sqrt_div (Real.exp_pos 1).le, inv_div]
    have he : Real.sqrt (Real.exp 1) ≠ 0 := (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne'
    have hG : Real.Gamma ((m : ℝ) + 1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp [he, hG]
  rw [hlim_eq] at hprod
  refine hprod.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hperm := MagicSquare.integral_uniformMagicSquare_eq_perm_weighted n
    (fun A ↦ ((MagicSquare.largestComponentSize A : ℝ) / (n : ℝ)) ^ m)
    (fun c ↦ (((sSup {k : ℕ | 1 ≤ k ∧ 0 < c k} : ℕ) : ℝ) / (n : ℝ)) ^ m)
    (fun A ↦ by rw [MagicSquare.largestComponentSize_def])
  have hint_eq : ∫ π, (((sSup {k : ℕ | 1 ≤ k ∧ 0 < permCycleCount π k} : ℕ) : ℝ) /
          (n : ℝ)) ^ m *
        (2 : ℝ) ^ (-((π.totalCycleCount : ℤ) - (π.fixedPointCount : ℤ)))
        ∂Equiv.Perm.uniformMeasure (Fin n) =
      (n : ℝ)⁻¹ ^ m * weightedLargestCycleMoment n m := by
    rw [weightedLargestCycleMoment_def, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun π ↦ ?_)
    have hL : sSup {k : ℕ | 1 ≤ k ∧ 0 < permCycleCount π k} =
        largestCycleLength π := by
      rw [largestCycleLength_def]
    have hle : π.fixedPointCount ≤ π.totalCycleCount := by
      rw [Equiv.Perm.totalCycleCount_eq_card_cycleType_add_fixedPointCount]; omega
    have hnf : (2 : ℝ) ^ (-((π.totalCycleCount : ℤ) - (π.fixedPointCount : ℤ))) =
        (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) := by
      rw [nonFixedCycleCount_def, ← Real.rpow_intCast, Nat.cast_sub hle]
      congr 1; push_cast; ring
    dsimp only
    rw [hL, hnf, div_eq_mul_inv, mul_pow]
    ring
  have hbeta_inv_n : (n ! : ℝ) ^ 2 / (MagicSquare.magicSquareCount n 2 : ℝ) =
      (magicSquareBeta n)⁻¹ := by
    rw [magicSquareBeta_def, inv_div]
  dsimp only
  rw [hperm, hint_eq, hbeta_inv_n]
  have hrpow : (n : ℝ) ^ ((m : ℝ) - 1 / 2) = (n : ℝ) ^ m / Real.sqrt n := by
    rw [Real.rpow_sub hn_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hbeta_ne : magicSquareBeta n ≠ 0 := by
    rw [magicSquareBeta_def]
    exact div_ne_zero (Nat.cast_ne_zero.mpr (MagicSquare.magicSquareCount_pos n 2).ne')
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
  have hsqn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  rw [hrpow, mul_inv, inv_pow]
  field_simp [hn_ne, hbeta_ne, hsqn_ne]

end SqueezeAndTauberian

end Papers.arxiv_2410_10334
