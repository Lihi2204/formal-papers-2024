module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Giordano, "A mathematical definition
   of complex adaptive system as interaction space", arXiv:2407.02181 (v1),
   https://arxiv.org/abs/2407.02181. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2407_02181.EvolutionPrinciple

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Power-Law Distributions via Mandelbrot's Principle

This module formalizes Mandelbrot's variational derivation of power-law distributions in
interaction spaces, the language-evolution interaction space example, and the emergent-pattern
cost-to-diversification ratio bounds from Paolo Giordano, *A mathematical definition of complex
adaptive system as interaction space* (`arXiv:2407.02181v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_02181.coordPartialDeriv`, `Papers.arxiv_2407_02181.stateDiversification`,
  `Papers.arxiv_2407_02181.powerLawNorm`, `Papers.arxiv_2407_02181.languageEvolutionIS`:
  coordinate partial derivatives, state diversification entropy, normalization, and language IS.
- `Papers.arxiv_2407_02181.not_exists_open_coord_isProbDist`,
  `Papers.arxiv_2407_02181.exists_simplex_counterexample_powerLaw`: open-domain and unshifted
  partial-derivative disproofs.
- `Papers.arxiv_2407_02181.powerLaw_of_simplex_min`,
  `Papers.arxiv_2407_02181.powerLaw_of_nonneg_first_partial`: repaired power-law variational
  theorems on open simplex slices.
- `Papers.arxiv_2407_02181.ratio_min_of_emergent_cost_and_diversification`,
  `Papers.arxiv_2407_02181.ratio_min_of_isEmergentPattern`: emergent-pattern minimization of the
  expected-cost-to-diversification ratio.

## Source correspondence

- `IS_cas.tex` (`arXiv:2407.02181v1`), Section 6:
  `coordPartialDeriv`, `stateDiversification`,
  `stateDiversification_eq_finiteShannonEntropy_div_log_two`,
  `stateDiversification_eq_diversificationForceReal`, `averageCost_eq_neg_unificationForceReal`,
  `powerLawNorm`, `languageEvolutionIS`, `isPopulationInteractionFamily_languageEvolutionIS_iff`,
  `isPopulationInteractionFamily_languageEvolutionIS_univ`, `not_exists_open_coord_isProbDist`,
  `exists_simplex_counterexample_powerLaw`, `powerLaw_of_simplex_min`,
  `powerLaw_of_nonneg_first_partial`, `ratio_min_of_emergent_cost_and_diversification`,
  `ratio_min_of_isEmergentPattern`.

## Formalization Notes

In `IS_cas.tex` (`arXiv:2407.02181v1`), Section 6, `\label{thm:powerLaw}` states simultaneously
that `S_P ⊆ ℝ^n` is open in `ℝ^n`, `y ∈ S_P`, and the first `d` coordinates form a probability
distribution on `S_P`, and imposes an upper bound only on `\partial_{x_k} E_P(y)` for `k ≥ 2`.
No nonempty open subset of `ℝ^n` can satisfy `\sum_{j=1}^d x_j = 1` for `d ≥ 1`
(`not_exists_open_coord_isProbDist`), and on the relative open simplex slice
`S_P = {x ∈ U | ∑_{j=1}^d x_j = 1}` of an open set `U ⊆ ℝ^n`, unconstrained bounds on
`\partial_{x_k} E_P(y)` fail when `\partial_{x_1} E_P(y) < 0`
(`exists_simplex_counterexample_powerLaw`). Bounding `\partial_{x_k} E_P(y) - \partial_{x_1} E_P(y)`
(or additionally assuming `0 ≤ \partial_{x_1} E_P(y)`) yields `powerLaw_of_simplex_min` and
`powerLaw_of_nonneg_first_partial`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2407_02181

open MeasureTheory InformationTheory ProbabilityTheory

/-! ### Coordinate partial derivatives, state diversification, and language-evolution IS -/

/-- Partial derivative `\partial f / \partial x_k (y)` along `EuclideanSpace.single k 1`. -/
noncomputable def coordPartialDeriv {n : ℕ} (k : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ f y (EuclideanSpace.single k 1)

lemma coordPartialDeriv_def {n : ℕ} (k : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    coordPartialDeriv k f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single k 1) := by rfl

@[simp]
lemma coordPartialDeriv_apply {n : ℕ} (k : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    coordPartialDeriv k f y = fderiv ℝ f y (EuclideanSpace.single k 1) := by rfl

/-- State-indexed base-2 Shannon diversification force
`D_{I_P}(x) = -\sum_{j=1}^d q_j(x) \log_2 q_j(x)`. -/
noncomputable def stateDiversification {n d : ℕ}
    (q : Fin d → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -∑ j : Fin d, q j x * Real.logb 2 (q j x)

lemma stateDiversification_def {n d : ℕ} (q : Fin d → EuclideanSpace ℝ (Fin n) → ℝ) :
    stateDiversification q = fun x ↦ -∑ j : Fin d, q j x * Real.logb 2 (q j x) := by rfl

@[simp]
lemma stateDiversification_apply {n d : ℕ} (q : Fin d → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    stateDiversification q x = -∑ j : Fin d, q j x * Real.logb 2 (q j x) := by rfl

/-- Bridge expressing `stateDiversification` as `finiteShannonEntropy` divided by `Real.log 2`. -/
theorem stateDiversification_eq_finiteShannonEntropy_div_log_two {n d : ℕ}
    (q : Fin d → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    stateDiversification q x = finiteShannonEntropy (fun j ↦ q j x) / Real.log 2 := by
  rw [stateDiversification_apply, finiteShannonEntropy_def, neg_div, Finset.sum_div]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ by rw [Real.logb, mul_div_assoc])

/-- Bridge identifying `stateDiversification q x` with `diversificationForceReal`. -/
theorem stateDiversification_eq_diversificationForceReal {n d : ℕ}
    {q : Fin d → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hp : IsProbDist (fun j ↦ q j x)) :
    stateDiversification q x =
      diversificationForceReal hp.toPMF.toMeasure.toProbabilityMeasure := by
  rw [stateDiversification_eq_finiteShannonEntropy_div_log_two,
    hp.finiteShannonEntropy_eq_pmfShannonEntropyReal,
    diversificationForceReal_eq_shannonEntropyReal_div_log_two]
  simp [shannonEntropyReal_toMeasure]

/-- Bridge identifying finite-population expected cost `\sum_k c_k(x) p_k(x)` with negated
`unificationForceReal`. -/
theorem averageCost_eq_neg_unificationForceReal {n : ℕ}
    {p c : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hp : IsProbDist (fun k ↦ p k x)) :
    (∑ k : Fin n, c k x * p k x) =
      -unificationForceReal hp.toPMF.toMeasure.toProbabilityMeasure (fun k ↦ c k x) := by
  rw [unificationForceReal_eq_neg_sum, neg_neg]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Measure.coe_toProbabilityMeasure, measureReal_def,
    PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k), hp.toReal_toPMF_apply, mul_comm]

/-- Power-law normalization factor `N(y) = \sum_{k=1}^d k^{-\alpha_k(y) D_{I_P}(y) / E_P(y)}`. -/
noncomputable def powerLawNorm {n d : ℕ} (q : Fin d → EuclideanSpace ℝ (Fin n) → ℝ)
    (E_P : EuclideanSpace ℝ (Fin n) → ℝ) (α : Fin d → EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin d, ((k.1 + 1 : ℝ)) ^ (-α k y * (stateDiversification q y / E_P y))

lemma powerLawNorm_def {n d : ℕ} (q : Fin d → EuclideanSpace ℝ (Fin n) → ℝ)
    (E_P : EuclideanSpace ℝ (Fin n) → ℝ) (α : Fin d → EuclideanSpace ℝ (Fin n) → ℝ) :
    powerLawNorm q E_P α = fun y ↦
      ∑ k : Fin d, ((k.1 + 1 : ℝ)) ^ (-α k y * (stateDiversification q y / E_P y)) := by rfl

@[simp]
lemma powerLawNorm_apply {n d : ℕ} (q : Fin d → EuclideanSpace ℝ (Fin n) → ℝ)
    (E_P : EuclideanSpace ℝ (Fin n) → ℝ) (α : Fin d → EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    powerLawNorm q E_P α y =
      ∑ k : Fin d, ((k.1 + 1 : ℝ)) ^ (-α k y * (stateDiversification q y / E_P y)) := by rfl

/-- Interaction space of `n` evolving words with self-evolution interactions `i_j : j → j`. -/
def languageEvolutionIS (n : ℕ) : InteractionSpace (Fin n) (Fin n) where
  tst := 0
  tend := 1
  tst_le_tend := zero_le_one
  agents j := {j}
  propagator j := j
  patient j := j
  Resource _ := ℝ
  ProperSpace _ := ℝ

@[simp]
lemma languageEvolutionIS_agents (n : ℕ) (j : Fin n) :
    (languageEvolutionIS n).agents j = {j} := by rfl

/-- In `languageEvolutionIS n`, a family of interactions `I_P` is a population interaction family
for `P` if and only if `I_P ⊆ P`. -/
theorem isPopulationInteractionFamily_languageEvolutionIS_iff {n : ℕ} {P I_P : Set (Fin n)} :
    (languageEvolutionIS n).IsPopulationInteractionFamily P I_P ↔ I_P ⊆ P := by
  simp [Set.subset_def]

/-- Every subset `I_P ⊆ Fin n` is a population interaction family for `Set.univ`. -/
theorem isPopulationInteractionFamily_languageEvolutionIS_univ (n : ℕ) (I_P : Set (Fin n)) :
    (languageEvolutionIS n).IsPopulationInteractionFamily Set.univ I_P :=
  isPopulationInteractionFamily_languageEvolutionIS_iff.mpr (Set.subset_univ I_P)

/-! ### Compiled-source discrepancy disproofs -/

private lemma coord_hasFDerivAt {n : ℕ} (j : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) (EuclideanSpace.proj (𝕜 := ℝ) j) y :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt

private lemma coord_continuous {n : ℕ} (j : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous

private lemma coord_contDiff_one {n : ℕ} (j : Fin n) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

private lemma sum_coord_add_smul_sub_single {n d : ℕ} (hd : d ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) (m k : Fin d) :
    ∑ j : Fin d, (x + c • (EuclideanSpace.single (m.castLE hd) (1 : ℝ) -
      EuclideanSpace.single (k.castLE hd) (1 : ℝ))) (j.castLE hd) =
      ∑ j : Fin d, x (j.castLE hd) := by
  have hterm : ∀ j : Fin d,
      (x + c • (EuclideanSpace.single (m.castLE hd) (1 : ℝ) -
        EuclideanSpace.single (k.castLE hd) (1 : ℝ))) (j.castLE hd) =
      x (j.castLE hd) + c * (if j = m then 1 else 0) - c * (if j = k then 1 else 0) := fun j ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.single_apply,
      (Fin.castLE_injective hd).eq_iff]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; simp

private lemma stateDiversification_pos_of_pos {d : ℕ} (hd : 2 ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hx_pos : ∀ j : Fin d, 0 < x j)
    (hx_sum : ∑ j : Fin d, x j = 1) :
    0 < stateDiversification (fun j z ↦ z j) x := by
  rw [stateDiversification_eq_finiteShannonEntropy_div_log_two]
  refine div_pos ?_ (Real.log_pos one_lt_two)
  rw [finiteShannonEntropy_eq_sum_negMulLog]
  let j0 : Fin d := ⟨0, by omega⟩
  let j1 : Fin d := ⟨1, by omega⟩
  have h01 : j0 ≠ j1 := by simp [j0, j1]
  have hprob : IsProbDist (fun j : Fin d ↦ x j) := ⟨fun j ↦ (hx_pos j).le, hx_sum⟩
  have hx0_lt : x j0 < 1 := by
    have hpair : x j0 + x j1 ≤ ∑ j : Fin d, x j := by
      simpa [Finset.sum_pair h01] using Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ {j0, j1}) fun j _ _ ↦ (hx_pos j).le
    linarith [hx_pos j1]
  have h0_pos : 0 < Real.negMulLog (x j0) := by
    rw [Real.negMulLog]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (hx_pos j0)) (Real.log_neg (hx_pos j0) hx0_lt)
  exact Finset.sum_pos' (fun j _ ↦ Real.negMulLog_nonneg (hx_pos j).le (hprob.le_one j))
    ⟨j0, Finset.mem_univ j0, h0_pos⟩

/-- No nonempty open subset `S_P` of `EuclideanSpace ℝ (Fin n)` can have its first `d ≥ 1`
coordinates form a probability distribution at every point `x ∈ S_P`. -/
theorem not_exists_open_coord_isProbDist {n d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ n) :
    ¬ ∃ (S_P : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)),
      IsOpen S_P ∧ y ∈ S_P ∧ ∀ x ∈ S_P, IsProbDist (fun j : Fin d ↦ x (j.castLE hd)) := by
  rintro ⟨S_P, y, hOpen, hy, hProb⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hOpen y hy
  let j0 : Fin d := ⟨0, hd1⟩
  let z : EuclideanSpace ℝ (Fin n) := y + (r / 2) • EuclideanSpace.single (j0.castLE hd) (1 : ℝ)
  have hz_mem : z ∈ S_P := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_of_pos (half_pos hr)]; linarith
  have hy_sum : ∑ j : Fin d, y (j.castLE hd) = 1 := (hProb y hy).sum_eq_one
  have hz_sum : ∑ j : Fin d, z (j.castLE hd) = 1 := (hProb z hz_mem).sum_eq_one
  have hdiff : ∑ j : Fin d, z (j.castLE hd) = (∑ j : Fin d, y (j.castLE hd)) + r / 2 := by
    have hterm : ∀ j : Fin d, z (j.castLE hd) =
        y (j.castLE hd) + if j = j0 then r / 2 else 0 := fun j ↦ by
      simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        (Fin.castLE_injective hd).eq_iff]; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib]; simp
  linarith

/-- Counterexample on the open simplex slice `S_P = {x ∈ U | ∑ j, x j = 1}` in `ℝ^3` showing
that bounding `\partial_{x_k} E_P(y) ≤ \alpha_k(y) \log_2(k + 1)` for `k ≥ 1` without subtracting
`\partial_{x_0} E_P(y)` fails both conclusions when `\partial_{x_0} E_P(y) < 0`. -/
theorem exists_simplex_counterexample_powerLaw :
    let U : Set (EuclideanSpace ℝ (Fin 3)) :=
      {x | (∀ j : Fin 3, 0 < x j) ∧ ∑ j : Fin 3, x j < 3 / 2}
    let S_P : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ U | ∑ j : Fin 3, x j = 1}
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 / 3 : ℝ))
    let q : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun j x ↦ x j
    let E_P : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 2 - ∑ j : Fin 3, x j
    let α : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ _ ↦ -1 / 2
    IsOpen U ∧ y ∈ S_P ∧ (∀ j : Fin 3, ContDiffOn ℝ 1 (q j) U) ∧ ContDiffOn ℝ 1 E_P U ∧
      (∀ x ∈ S_P, IsProbDist (fun j : Fin 3 ↦ q j x)) ∧ (∀ x ∈ S_P, 0 < E_P x) ∧
      0 < E_P y / stateDiversification q y ∧
      (∀ x ∈ S_P, E_P y / stateDiversification q y ≤ E_P x / stateDiversification q x) ∧
      (∀ k : Fin 3, 1 ≤ k.1 → coordPartialDeriv k E_P y ≤ α k y * Real.logb 2 (k.1 + 1)) ∧
      Real.exp 1 ≤ 1 / q 0 y ∧ 1 / q 0 y ≤ powerLawNorm q E_P α y ∧
      ¬ (∀ k : Fin 3,
          q k y = q 0 y * ((k.1 + 1 : ℝ)) ^ (-α k y * (stateDiversification q y / E_P y))) ∧
      q 0 y ≠ 1 / powerLawNorm q E_P α y := by
  intro U S_P y q E_P α
  have hU : IsOpen U := by
    have hU_eq : U = (⋂ j : Fin 3, {x : EuclideanSpace ℝ (Fin 3) | 0 < x j}) ∩
        {x : EuclideanSpace ℝ (Fin 3) | ∑ j : Fin 3, x j < 3 / 2} := by ext x; simp [U]
    exact hU_eq ▸ (isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const
      (coord_continuous j)).inter (isOpen_lt (by fun_prop) continuous_const)
  have hy : y ∈ S_P := ⟨⟨fun _ ↦ by simp [y], by simp [y]; norm_num⟩, by simp [y]⟩
  have hq_prob : ∀ x ∈ S_P, IsProbDist (fun j : Fin 3 ↦ q j x) :=
    fun x hx ↦ ⟨fun j ↦ (hx.1.1 j).le, hx.2⟩
  have hE_eq : ∀ x ∈ S_P, E_P x = 1 := fun x hx ↦ by simp only [E_P, hx.2]; norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hDy : stateDiversification q y = Real.logb 2 3 := by
    simp only [stateDiversification_apply, q, y, Fin.sum_univ_three]
    change -((1 / 3 : ℝ) * Real.logb 2 (1 / 3) + (1 / 3) * Real.logb 2 (1 / 3) +
      (1 / 3) * Real.logb 2 (1 / 3)) = Real.logb 2 3
    rw [show (1 / 3 : ℝ) = 3⁻¹ by norm_num, Real.logb_inv]; ring
  have hDy_pos : 0 < stateDiversification q y := hDy ▸ Real.logb_pos one_lt_two (by norm_num)
  have hDx_le : ∀ x ∈ S_P, stateDiversification q x ≤ stateDiversification q y := fun x hx ↦ by
    rw [stateDiversification_eq_finiteShannonEntropy_div_log_two, hDy, Real.logb]
    exact div_le_div_of_nonneg_right
      ((finiteShannonEntropy_le_log_card (hq_prob x hx)).trans_eq (by norm_num)) hlog2.le
  have hderiv : ∀ k : Fin 3, coordPartialDeriv k E_P y = -1 := fun k ↦ by
    have hf : HasFDerivAt E_P (0 - ∑ j : Fin 3, EuclideanSpace.proj (𝕜 := ℝ) j) y :=
      (hasFDerivAt_const (2 : ℝ) y).fun_sub (HasFDerivAt.fun_sum fun j _ ↦ coord_hasFDerivAt j y)
    rw [coordPartialDeriv_apply, hf.fderiv]; fin_cases k <;> simp [Fin.sum_univ_three]
  have hα_bound : ∀ k : Fin 3, 1 ≤ k.1 →
      coordPartialDeriv k E_P y ≤ α k y * Real.logb 2 (k.1 + 1) := by
    intro k hk; rw [hderiv k]; fin_cases k
    · simp at hk
    · simp only [α, Nat.cast_one]
      rw [show (1 + 1 : ℝ) = 2 by norm_num, Real.logb_self_eq_one one_lt_two]; norm_num
    · have hlog3 : Real.logb 2 (((2 : Fin 3).1 : ℝ) + 1) ≤ 2 := by
        rw [show (((2 : Fin 3).1 : ℝ) + 1) = 3 by norm_num, Real.logb, div_le_iff₀ hlog2,
          show (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; push_cast; rfl]
        exact Real.log_le_log (by norm_num) (by norm_num)
      simpa [α] using (by norm_num : (-1 : ℝ) = (-1 / 2) * 2).trans_le
        (mul_le_mul_of_nonpos_left hlog3 (by norm_num : (-1 / 2 : ℝ) ≤ 0))
  have hβ_pos : 0 < -α 1 y * (stateDiversification q y / E_P y) := by
    rw [hE_eq y hy, div_one]; simp only [α]; linarith
  have hN_gt : 3 < powerLawNorm q E_P α y := by
    rw [powerLawNorm_apply, Fin.sum_univ_three]
    have hexp_eq : ∀ k : Fin 3, -α k y * (stateDiversification q y / E_P y) =
        -α 1 y * (stateDiversification q y / E_P y) := fun _ ↦ rfl
    rw [hexp_eq 0, hexp_eq 2]
    simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, Real.one_rpow, Fin.val_one,
      Nat.cast_one, Fin.val_two, Nat.cast_ofNat]
    linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 1 + 1) hβ_pos,
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2 + 1) hβ_pos]
  have hq0 : q 0 y = 1 / 3 := by simp [q, y]
  refine ⟨hU, hy, fun j ↦ (coord_contDiff_one j).contDiffOn,
    (contDiff_const.sub (ContDiff.sum fun j _ ↦ coord_contDiff_one j)).contDiffOn, hq_prob,
    fun x hx ↦ by rw [hE_eq x hx]; exact zero_lt_one,
    by rw [hE_eq y hy]; exact div_pos zero_lt_one hDy_pos,
    fun x hx ↦ by
      rw [hE_eq y hy, hE_eq x hx]
      exact one_div_le_one_div_of_le
        (stateDiversification_pos_of_pos (by decide) hx.1.1 hx.2) (hDx_le x hx),
    hα_bound, by rw [hq0]; linarith [Real.exp_one_lt_d9], by rw [hq0]; linarith, ?_, ?_⟩
  · intro h_all
    have h1 := h_all 1
    change (1 / 3 : ℝ) = (1 / 3) * (((1 : ℕ) + 1 : ℝ)) ^
      (-α 1 y * (stateDiversification q y / E_P y)) at h1
    have h2 : (1 : ℝ) < ((1 : ℕ) + 1 : ℝ) ^ (-α 1 y * (stateDiversification q y / E_P y)) := by
      push_cast; exact Real.one_lt_rpow (by norm_num) hβ_pos
    nlinarith
  · rw [hq0]; intro h_eq
    rw [div_eq_div_iff (by norm_num) (by linarith : powerLawNorm q E_P α y ≠ 0)] at h_eq; linarith

/-! ### Repaired power-law theorem on open simplex slices -/

private lemma pos_coord_of_mem_simplex_slice {n d : ℕ} (hd : d ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {q : Fin d → EuclideanSpace ℝ (Fin n) → ℝ}
    (hq_prob : ∀ x ∈ {x ∈ U | ∑ j : Fin d, x (j.castLE hd) = 1}, IsProbDist (fun j ↦ q j x))
    (hq_coord : ∀ x ∈ {x ∈ U | ∑ j : Fin d, x (j.castLE hd) = 1},
      ∀ j : Fin d, q j x = x (j.castLE hd))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ {x ∈ U | ∑ j : Fin d, x (j.castLE hd) = 1})
    (k : Fin d) : 0 < x (k.castLE hd) := by
  refine lt_of_le_of_ne (hq_coord x hx k ▸ (hq_prob x hx).nonneg k) fun hzero ↦ ?_
  obtain ⟨m, hm_pos⟩ := (hq_prob x hx).exists_pos
  rw [hq_coord x hx m] at hm_pos
  have hmk : m ≠ k := fun h ↦ by subst h; linarith
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx.1
  let v : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single (m.castLE hd) (1 : ℝ) - EuclideanSpace.single (k.castLE hd) (1 : ℝ)
  let z : EuclideanSpace ℝ (Fin n) := x + (r / 4) • v
  have hz_U : z ∈ U := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < r / 4)]
    have hv_norm : ‖v‖ ≤ 2 := (norm_sub_le _ _).trans_eq (by simp [PiLp.norm_single]; norm_num)
    nlinarith
  have hz_mem : z ∈ {x ∈ U | ∑ j : Fin d, x (j.castLE hd) = 1} :=
    ⟨hz_U, (sum_coord_add_smul_sub_single hd x (r / 4) m k).trans hx.2⟩
  have hz_nonneg : 0 ≤ z (k.castLE hd) := hq_coord z hz_mem k ▸ (hq_prob z hz_mem).nonneg k
  have hzk : z (k.castLE hd) = -(r / 4) := by
    simp [z, v, (Fin.castLE_injective hd).eq_iff, hmk.symm, ← hzero]
  linarith

private lemma hasDerivAt_mul_logb_two {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t * Real.logb 2 t) ((Real.log u + 1) / Real.log 2) u := by
  have heq : (fun t : ℝ ↦ t * Real.logb 2 t) = fun t : ℝ ↦ (t * Real.log t) / Real.log 2 := by
    ext t; rw [Real.logb, mul_div_assoc]
  exact heq ▸ (Real.hasDerivAt_mul_log hu).div_const (Real.log 2)

/-- Sharp repaired power-law theorem on the relative open simplex slice
`S_P = {x ∈ U | ∑_{j=0}^{d-1} x_j = 1}` of an open set `U ⊆ ℝ^n`: minimizing `E_P / D_{I_P}` at
`y ∈ S_P` under `\partial_{x_k} E_P(y) - \partial_{x_0} E_P(y) ≤ \alpha_k(y) \log_2(k + 1)` and
`1 / q_0(y) ≤ N(y)` forces `q_k(y) = q_0(y) (k + 1)^{-\alpha_k(y) D_{I_P}(y) / E_P(y)}` and
`q_0(y) = 1 / N(y)`. -/
theorem powerLaw_of_simplex_min {n d : ℕ} (hd0 : 0 < d) (hd : d ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ {x ∈ U | ∑ j : Fin d, x (j.castLE hd) = 1})
    {q : Fin d → EuclideanSpace ℝ (Fin n) → ℝ}
    (hq_prob : ∀ x ∈ {x ∈ U | ∑ j : Fin d, x (j.castLE hd) = 1}, IsProbDist (fun j ↦ q j x))
    (hq_coord : ∀ x ∈ {x ∈ U | ∑ j : Fin d, x (j.castLE hd) = 1},
      ∀ j : Fin d, q j x = x (j.castLE hd))
    {E_P : EuclideanSpace ℝ (Fin n) → ℝ} (hE_diff : ContDiffOn ℝ 1 E_P U)
    (hE_pos : ∀ x ∈ {x ∈ U | ∑ j : Fin d, x (j.castLE hd) = 1}, 0 < E_P x)
    (hmin_pos : 0 < E_P y / stateDiversification q y)
    (hmin : ∀ x ∈ {x ∈ U | ∑ j : Fin d, x (j.castLE hd) = 1},
      E_P y / stateDiversification q y ≤ E_P x / stateDiversification q x)
    {α : Fin d → EuclideanSpace ℝ (Fin n) → ℝ}
    (hα : ∀ k : Fin d, 1 ≤ k.1 →
      coordPartialDeriv (k.castLE hd) E_P y -
        coordPartialDeriv ((⟨0, hd0⟩ : Fin d).castLE hd) E_P y ≤
          α k y * Real.logb 2 (k.1 + 1))
    (hN : 1 / q ⟨0, hd0⟩ y ≤ powerLawNorm q E_P α y) :
    (∀ k : Fin d,
        q k y = q ⟨0, hd0⟩ y * ((k.1 + 1 : ℝ)) ^ (-α k y * (stateDiversification q y / E_P y))) ∧
      q ⟨0, hd0⟩ y = 1 / powerLawNorm q E_P α y := by
  let j0 : Fin d := ⟨0, hd0⟩
  have hy_pos : ∀ j : Fin d, 0 < y (j.castLE hd) :=
    pos_coord_of_mem_simplex_slice hd hU hq_prob hq_coord hy
  have hEy_pos : 0 < E_P y := hE_pos y hy
  have hDy_pos : 0 < stateDiversification q y := by
    rcases div_pos_iff.mp hmin_pos with ⟨_, hD⟩ | ⟨hE_neg, _⟩
    · exact hD
    · linarith
  have hE_fderiv : DifferentiableAt ℝ E_P y :=
    (hE_diff.contDiffAt (hU.mem_nhds hy.1)).differentiableAt one_ne_zero
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hterm_ge : ∀ k : Fin d,
      q j0 y * ((k.1 + 1 : ℝ)) ^ (-α k y * (stateDiversification q y / E_P y)) ≤ q k y := by
    intro k
    by_cases hk0 : k = j0
    · subst hk0; simp [j0]
    · have hk1 : 1 ≤ k.1 := Nat.one_le_iff_ne_zero.mpr fun hval ↦ hk0 (Fin.ext hval)
      let ik : Fin n := k.castLE hd
      let i0 : Fin n := j0.castLE hd
      let v : EuclideanSpace ℝ (Fin n) :=
        EuclideanSpace.single ik (1 : ℝ) - EuclideanSpace.single i0 (1 : ℝ)
      let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ y + t • v
      have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
      have hγ_sum : ∀ t : ℝ, ∑ j : Fin d, (γ t) (j.castLE hd) = 1 := fun t ↦
        (sum_coord_add_smul_sub_single hd y t k j0).trans hy.2
      let D_coord : ℝ → ℝ :=
        fun t ↦ -∑ j : Fin d, (γ t) (j.castLE hd) * Real.logb 2 ((γ t) (j.castLE hd))
      have hD0 : D_coord 0 = stateDiversification q y := by
        simp only [D_coord, γ, zero_smul, add_zero, stateDiversification_apply]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ by rw [hq_coord y hy j])
      let φ : ℝ → ℝ := fun t ↦ E_P (γ t) / D_coord t
      have hφ_min : IsLocalMin φ 0 := by
        filter_upwards [hγ_cont.continuousAt.preimage_mem_nhds
          (hU.mem_nhds (by simpa [γ] using hy.1))] with t ht
        have hγt : γ t ∈ {x ∈ U | ∑ j : Fin d, x (j.castLE hd) = 1} := ⟨ht, hγ_sum t⟩
        have hDt : D_coord t = stateDiversification q (γ t) := by
          simp only [D_coord, stateDiversification_apply]
          exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ by rw [hq_coord (γ t) hγt j])
        simpa [φ, γ, hD0, hDt] using hmin (γ t) hγt
      have hγ_deriv : HasDerivAt γ v 0 :=
        (one_smul ℝ v) ▸ ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
      have hE_comp : HasDerivAt (fun t ↦ E_P (γ t))
          (coordPartialDeriv ik E_P y - coordPartialDeriv i0 E_P y) 0 := by
        have hf : HasFDerivAt E_P (fderiv ℝ E_P y) (γ 0) :=
          (show y = γ 0 by simp [γ]) ▸ hE_fderiv.hasFDerivAt
        have hv_map : fderiv ℝ E_P y v =
            coordPartialDeriv ik E_P y - coordPartialDeriv i0 E_P y := by
          simp [v, map_sub, coordPartialDeriv_apply]
        exact hv_map ▸ hf.comp_hasDerivAt 0 hγ_deriv
      have hD_deriv : HasDerivAt D_coord (-(Real.logb 2 (y ik) - Real.logb 2 (y i0))) 0 := by
        have hsum_deriv : HasDerivAt
            (fun t ↦ ∑ j : Fin d, (γ t) (j.castLE hd) * Real.logb 2 ((γ t) (j.castLE hd)))
            (∑ j : Fin d, ((Real.log (y (j.castLE hd)) + 1) / Real.log 2) *
              v (j.castLE hd)) 0 := by
          refine HasDerivAt.fun_sum fun j _ ↦ ?_
          have hbase : HasDerivAt (fun t : ℝ ↦ t * Real.logb 2 t)
              ((Real.log (y (j.castLE hd)) + 1) / Real.log 2) ((γ 0) (j.castLE hd)) := by
            rw [show (γ 0) (j.castLE hd) = y (j.castLE hd) by simp [γ]]
            exact hasDerivAt_mul_logb_two (hy_pos j).ne'
          exact hbase.comp 0 ((coord_hasFDerivAt (j.castLE hd) (γ 0)).comp_hasDerivAt 0 hγ_deriv)
        have hval_eq : (∑ j : Fin d, ((Real.log (y (j.castLE hd)) + 1) / Real.log 2) *
            v (j.castLE hd)) = Real.logb 2 (y ik) - Real.logb 2 (y i0) := by
          have hv_eval : ∀ j : Fin d, v (j.castLE hd) =
              (if j = k then 1 else 0) - (if j = j0 then 1 else 0) := fun j ↦ by
            simp [v, ik, i0, (Fin.castLE_injective hd).eq_iff]
          simp_rw [hv_eval, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Real.logb]; ring
        exact (hval_eq ▸ hsum_deriv).neg
      have hzero := hφ_min.hasDerivAt_eq_zero (hE_comp.fun_div hD_deriv (hD0 ▸ hDy_pos.ne'))
      have hE0 : E_P (γ 0) = E_P y := by simp [γ]
      rw [hE0, hD0, div_eq_zero_iff] at hzero
      have hnum : (coordPartialDeriv ik E_P y - coordPartialDeriv i0 E_P y) *
          stateDiversification q y + E_P y * (Real.logb 2 (y ik) - Real.logb 2 (y i0)) = 0 :=
        hzero.elim (fun h ↦ by linarith) fun h ↦ absurd h (pow_ne_zero 2 hDy_pos.ne')
      have hlogb_diff : (-α k y * (stateDiversification q y / E_P y)) * Real.logb 2 (k.1 + 1) ≤
          Real.logb 2 (y ik) - Real.logb 2 (y i0) := by
        have hmul := mul_le_mul_of_nonneg_left (hα k hk1) (div_pos hDy_pos hEy_pos).le
        have heq_diff : Real.logb 2 (y ik) - Real.logb 2 (y i0) =
            -(stateDiversification q y / E_P y) *
              (coordPartialDeriv ik E_P y - coordPartialDeriv i0 E_P y) := by
          apply eq_of_sub_eq_zero; field_simp [hEy_pos.ne']; linarith
        linarith
      have hlog_ineq : Real.log (y i0) +
          (-α k y * (stateDiversification q y / E_P y)) * Real.log (k.1 + 1) ≤
            Real.log (y ik) := by
        have hmul2 := mul_le_mul_of_nonneg_right hlogb_diff hlog2.le
        simp only [Real.logb, sub_mul, mul_assoc, div_mul_cancel₀ _ hlog2.ne'] at hmul2; linarith
      have hexp := Real.exp_le_exp.mpr hlog_ineq
      rw [Real.exp_add, Real.exp_log (hy_pos j0), Real.exp_log (hy_pos k),
        mul_comm (-α k y * (stateDiversification q y / E_P y)) (Real.log (k.1 + 1)),
        ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < k.1 + 1)] at hexp
      simpa [hq_coord y hy j0, hq_coord y hy k, ik, i0] using hexp
  have hq0_pos : 0 < q j0 y := hq_coord y hy j0 ▸ hy_pos j0
  have hsum_ge : q j0 y * powerLawNorm q E_P α y ≤ 1 := by
    rw [powerLawNorm_apply, Finset.mul_sum]
    exact (Finset.sum_le_sum fun k _ ↦ hterm_ge k).trans_eq (hq_prob y hy).sum_eq_one
  have hprod_eq : q j0 y * powerLawNorm q E_P α y = 1 :=
    le_antisymm hsum_ge (mul_comm (powerLawNorm q E_P α y) (q j0 y) ▸ (div_le_iff₀ hq0_pos).mp hN)
  have h_all : ∀ k : Fin d,
      q k y = q j0 y * ((k.1 + 1 : ℝ)) ^ (-α k y * (stateDiversification q y / E_P y)) := by
    have hsum_eq : (∑ k : Fin d,
        q j0 y * ((k.1 + 1 : ℝ)) ^ (-α k y * (stateDiversification q y / E_P y))) =
        ∑ k : Fin d, q k y := by
      rw [← Finset.mul_sum, ← powerLawNorm_apply, hprod_eq, (hq_prob y hy).sum_eq_one]
    exact fun k ↦ (((Finset.sum_eq_sum_iff_of_le fun j _ ↦ hterm_ge j).mp hsum_eq) k
      (Finset.mem_univ k)).symm
  exact ⟨h_all, eq_div_of_mul_eq (right_ne_zero_of_mul_eq_one hprod_eq) hprod_eq⟩

/-- Corollary of `powerLaw_of_simplex_min` when `0 ≤ \partial_{x_0} E_P(y)` and
`\partial_{x_k} E_P(y) ≤ \alpha_k(y) \log_2(k + 1)` for `k ≥ 1`. -/
theorem powerLaw_of_nonneg_first_partial {n d : ℕ} (hd0 : 0 < d) (hd : d ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ {x ∈ U | ∑ j : Fin d, x (j.castLE hd) = 1})
    {q : Fin d → EuclideanSpace ℝ (Fin n) → ℝ}
    (hq_prob : ∀ x ∈ {x ∈ U | ∑ j : Fin d, x (j.castLE hd) = 1}, IsProbDist (fun j ↦ q j x))
    (hq_coord : ∀ x ∈ {x ∈ U | ∑ j : Fin d, x (j.castLE hd) = 1},
      ∀ j : Fin d, q j x = x (j.castLE hd))
    {E_P : EuclideanSpace ℝ (Fin n) → ℝ} (hE_diff : ContDiffOn ℝ 1 E_P U)
    (hE_pos : ∀ x ∈ {x ∈ U | ∑ j : Fin d, x (j.castLE hd) = 1}, 0 < E_P x)
    (hmin_pos : 0 < E_P y / stateDiversification q y)
    (hmin : ∀ x ∈ {x ∈ U | ∑ j : Fin d, x (j.castLE hd) = 1},
      E_P y / stateDiversification q y ≤ E_P x / stateDiversification q x)
    (hdE0 : 0 ≤ coordPartialDeriv ((⟨0, hd0⟩ : Fin d).castLE hd) E_P y)
    {α : Fin d → EuclideanSpace ℝ (Fin n) → ℝ}
    (hα : ∀ k : Fin d, 1 ≤ k.1 →
      coordPartialDeriv (k.castLE hd) E_P y ≤ α k y * Real.logb 2 (k.1 + 1))
    (hN : 1 / q ⟨0, hd0⟩ y ≤ powerLawNorm q E_P α y) :
    (∀ k : Fin d,
        q k y = q ⟨0, hd0⟩ y * ((k.1 + 1 : ℝ)) ^ (-α k y * (stateDiversification q y / E_P y))) ∧
      q ⟨0, hd0⟩ y = 1 / powerLawNorm q E_P α y :=
  powerLaw_of_simplex_min hd0 hd hU hy hq_prob hq_coord hE_diff hE_pos hmin_pos hmin
    (fun k hk1 ↦ (sub_le_self _ hdE0).trans (hα k hk1)) hN

/-- Sufficient condition for minimizing `E_P / D_{I_P}` at an emergent state `y` that minimizes
`E_P` and maximizes `stateDiversification`. -/
theorem ratio_min_of_emergent_cost_and_diversification {n d : ℕ}
    {S_P : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    {q : Fin d → EuclideanSpace ℝ (Fin n) → ℝ} {E_P : EuclideanSpace ℝ (Fin n) → ℝ}
    (hEy : 0 < E_P y) (hDy : 0 < stateDiversification q y)
    (hE_min : ∀ x ∈ S_P, E_P y ≤ E_P x)
    (hD_max : ∀ x ∈ S_P, stateDiversification q x ≤ stateDiversification q y) :
    0 < E_P y / stateDiversification q y ∧
      ∀ x ∈ S_P, 0 < stateDiversification q x →
        E_P y / stateDiversification q y ≤ E_P x / stateDiversification q x :=
  ⟨div_pos hEy hDy, fun x hx hDx ↦ (div_le_div_iff₀ hDy hDx).mpr
    (mul_le_mul (hE_min x hx) (hD_max x hx) hDx.le (hEy.le.trans (hE_min x hx)))⟩

/-- At an emergent pattern `y_bar` of a finite population `P` and finite adaptive interaction
family `I_P`, strictly positive expected unification cost at `y_bar` and strictly positive sample
diversification at `(ω, s)` imply that the expected-cost-to-diversification ratio at `y_bar` is
strictly positive and at most the sample ratio at `(ω, s)`. -/
theorem ratio_min_of_isEmergentPattern {E I Ω : Type*} [MeasurableSpace E] [MeasurableSpace I]
    [MeasurableSpace Ω] {IS : InteractionSpace E I} {P : Set E} {I_P : Set I}
    [Finite P] [MeasurableSingletonClass P] [Fintype I_P]
    {proc : IS.StochasticRealization Ω} {M : IS.GlobalTrajectorySpace P I_P}
    {hM : proc.AdmitsTrajectorySpace M}
    {P_prob : M.Carrier → Fin 1 → ProbabilityMeasure P}
    {C_cost : M.Carrier → Fin 1 → P → ℝ}
    {Q_prob : M.GoodsCarrier → ProbabilityMeasure I_P}
    {y_bar : M.Carrier}
    (hem : IS.IsEmergentPattern proc M hM P_prob C_cost Q_prob y_bar)
    (hEy : 0 < -unificationForceReal (P_prob y_bar 0) (C_cost y_bar 0))
    (ω : Ω) (s : IS.timeInterval)
    (hDs : 0 < diversificationForceReal (Q_prob (proc.sampleGoods hM ω s))) :
    0 < (-unificationForceReal (P_prob y_bar 0) (C_cost y_bar 0)) /
          diversificationForceReal (Q_prob (M.goodsOf y_bar)) ∧
      (-unificationForceReal (P_prob y_bar 0) (C_cost y_bar 0)) /
          diversificationForceReal (Q_prob (M.goodsOf y_bar)) ≤
        (-unificationForceReal (P_prob (proc.sampleTrajectory hM ω s) 0)
            (C_cost (proc.sampleTrajectory hM ω s) 0)) /
          diversificationForceReal (Q_prob (proc.sampleGoods hM ω s)) := by
  rcases (IS.isEmergentPattern_def proc M hM P_prob C_cost Q_prob y_bar).mp hem with
    ⟨_, _, hC_nonneg, hunif, hdiv⟩
  have hunif_le : unificationForceReal (P_prob (proc.sampleTrajectory hM ω s) 0)
      (C_cost (proc.sampleTrajectory hM ω s) 0) ≤
        unificationForceReal (P_prob y_bar 0) (C_cost y_bar 0) := by
    have h := hunif ω s 0
    rw [unificationForce_eq_coe_of_finite _ (hC_nonneg _ 0),
      unificationForce_eq_coe_of_finite _ (hC_nonneg _ 0), EReal.coe_le_coe_iff] at h
    exact h
  have hE_le : -unificationForceReal (P_prob y_bar 0) (C_cost y_bar 0) ≤
      -unificationForceReal (P_prob (proc.sampleTrajectory hM ω s) 0)
        (C_cost (proc.sampleTrajectory hM ω s) 0) :=
    neg_le_neg hunif_le
  have hD_le : diversificationForceReal (Q_prob (proc.sampleGoods hM ω s)) ≤
      diversificationForceReal (Q_prob (M.goodsOf y_bar)) :=
    (diversificationForce_le_iff_real _ _).mp (hdiv ω s)
  have hDy : 0 < diversificationForceReal (Q_prob (M.goodsOf y_bar)) := hDs.trans_le hD_le
  exact ⟨div_pos hEy hDy, (div_le_div_iff₀ hDy hDs).mpr
    (mul_le_mul hE_le hD_le hDs.le (hEy.le.trans hE_le))⟩

end Papers.arxiv_2407_02181
