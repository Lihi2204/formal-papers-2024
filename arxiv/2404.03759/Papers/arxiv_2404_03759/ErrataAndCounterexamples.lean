module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Abolfazl Hashemi, "Localized
   Distributional Robustness in Submodular Multi-Task Subset Selection", arXiv:2404.03759 (v3),
   https://arxiv.org/abs/2404.03759v3, DOI: https://doi.org/10.1109/TSP.2024.3492165. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03759.Defs
public import Papers.arxiv_2404_03759.KLDuality
public import Papers.arxiv_2404_03759.KLAsymptotics
public import Papers.arxiv_2404_03759.KLHardSoftConcavity
public import Papers.arxiv_2404_03759.KLStrongDuality
public import Papers.arxiv_2404_03759.WeakSubmodularityAndAlgorithms

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Errata and Genuine-Carrier Counterexamples for `arXiv:2404.03759v3`

This module formalizes compiling genuine-carrier counterexamples (satisfying every standing
assumption of `arXiv:2404.03759v3`: normalized monotone submodular tasks `IsPolymatroidFn`,
reference distribution `IsProbDist Q`, regularization `0 < lam`, and cardinality bound `1 ≤ K`)
for the KL-regularized DRO, algorithmic, and boundary errata (see `LpDroErrata.lean` for
`\eqref{eq:equivalence}` and `L205`):

1. **Missing regularization factor $\lambda$ in Theorem 3 (`main.tex:502–531`)**: concrete `Fin 3`
   witness (`K = 1`, `r = 1`, `ε = 4/5`, `λ = 10`) violating the unscaled inequality while
   satisfying the $\lambda$-scaled repair.
2. **Online geometric weights $\Gamma$ (`main.tex:643`)**: exact sum identity
   `∑ t, onlinePaperWeights tw γ t = 1 - γ ^ tw`, refuting `IsProbDist` for all `γ > 0` (see
   `Defs.lean` and `OnlineAndWitness.lean` for the repaired normalized distribution
   `onlineGeomWeights` matching `L631`).
3. **Algorithm 1 binary-search midpoint (`main.tex:216`)**: `saturateWrongMidpoint` stagnates or
   escapes `[km, kM]`, whereas `saturateMidpoint` stays strictly in `Set.Ioo km kM` and halves the
   interval width.
4. **Boundary reference distributions (`Q_i = 0`, `main.tex:398, 403`)**: explicit `Q = ![1, 0]`
   counterexamples showing `gibbsDist f Q λ S = Q` without `f_0(S) = f_1(S)` and
   `lim_{λ → 0⁺} robustObj f Q λ S = 1 ≠ 0 = min_i f_i(S)` (see `KLAsymptotics.lean` for
   support-restricted repairs).
5. **Proof-step zero-marginal remark (`main.tex:564`) and large-radius KKT solvability
   (`main.tex:601–613`)**: concrete witnesses illustrating `0 / 0` marginal returns on dummy
   elements and non-existence of finite `λ* > 0` solving `\eqref{eq:therelation}` when
   `R ≥ -log Q_min`.

## Main declarations

* `exists_unscaled_theorem3_counterexample`.
* `sum_onlinePaperWeights`, `not_isProbDist_onlinePaperWeights`,
  `onlinePaperWeights_counterexample_fin_two`.
* `saturateWrongMidpoint_le_left`, `saturateWrongMidpoint_counterexample`,
  `saturateMidpoint_mem_Ioo`, `saturateMidpoint_halves_width`.
* `exists_gibbsDist_eq_ref_distinct_tasks`, `exists_robustObj_limit_ne_global_min`.
* `exists_weakSubmodular_zero_marginal_witness`, `exists_no_finite_lam_for_large_radius`.

## Source correspondence

* `main.tex` (`arXiv:2404.03759v3`):
  `L216` (Algorithm 1), `L398`, `L403`, `L502–531`, `L564`,
  `L601–613` (`\eqref{eq:therelation}`), and `L631–643`.
-/

public section

open scoped BigOperators Topology
open Filter ProbabilityTheory Optimization

namespace Papers.arxiv_2404_03759

private lemma inf'_univ_fin_two (g : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty g = min (g 0) (g 1) := by
  refine le_antisymm (le_min (Finset.inf'_le g (Finset.mem_univ 0))
    (Finset.inf'_le g (Finset.mem_univ 1))) ?_
  rw [Finset.le_inf'_iff]
  intro i _
  fin_cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

private def twoTaskUnitCover (i : Fin 2) (S : Finset (Fin 2)) : ℝ :=
  ∑ e ∈ S, if e = i then (1 : ℝ) else 0

private lemma isPolymatroidFn_twoTaskUnitCover (i : Fin 2) :
    IsPolymatroidFn (twoTaskUnitCover i) :=
  isPolymatroidFn_finsetSum fun e ↦ by split_ifs <;> norm_num

private lemma twoTaskUnitCover_zero_singleton : twoTaskUnitCover 0 {0} = 1 := by
  simp [twoTaskUnitCover]

private lemma twoTaskUnitCover_one_singleton : twoTaskUnitCover 1 {0} = 0 := by
  simp [twoTaskUnitCover]

/-! ### Unscaled Theorem 3 counterexample (`main.tex:502–531`) -/

section UnscaledTheorem3Erratum

/-- Counterexample refuting the unscaled KL-DRO Stochastic Greedy approximation inequality: for
`E = Fin 3`, `ι = Fin 2`, `D = Finset.univ`, `K = 1`, `r = 1`, `ε = 4/5`, `lam = 10`,
`Q = ![1/2, 1/2]`, and normalized monotone submodular `f i S = 10 · 1_{0 ∈ S}`, the sampling
threshold `3 * log(5/4) ≤ 1` and constrained optimality of `S_star = {0}` hold, yet for every
greedy scoring rule `score`,
`E[G(S)] = 10/3 < 10 - (1/e + 4/5) * h(S*) / (1 - h(S*))`, while the `λ`-scaled repair holds. -/
theorem exists_unscaled_theorem3_counterexample :
    ∃ (f : Fin 2 → Finset (Fin 3) → ℝ) (Q : Fin 2 → ℝ) (S_star : Finset (Fin 3)),
      (∀ i, IsPolymatroidFn (f i)) ∧ IsProbDist Q ∧
      ((Finset.univ : Finset (Fin 3)).card : ℝ) / (1 : ℕ) * Real.log (1 / (4 / 5 : ℝ)) ≤
        (1 : ℕ) ∧
      S_star ⊆ Finset.univ ∧ S_star.card ≤ 1 ∧
      (∀ S ⊆ Finset.univ, S.card ≤ 1 → robustObj f Q 10 S ≤ robustObj f Q 10 S_star) ∧
      0 < 1 - robustAtomSum f Q 10 S_star ∧
      ∀ score : Fin 3 → Finset (Fin 3) → ℝ,
        stochasticGreedyExpected (robustObj f Q 10) score Finset.univ 1 1 = 10 / 3 ∧
        stochasticGreedyExpected (robustObj f Q 10) score Finset.univ 1 1 <
          robustObj f Q 10 S_star -
            (1 / Real.exp 1 + 4 / 5) *
              (robustAtomSum f Q 10 S_star / (1 - robustAtomSum f Q 10 S_star)) ∧
        robustObj f Q 10 S_star -
            (1 / Real.exp 1 + 4 / 5) *
              (10 * robustAtomSum f Q 10 S_star / (1 - robustAtomSum f Q 10 S_star)) ≤
          stochasticGreedyExpected (robustObj f Q 10) score Finset.univ 1 1 := by
  let f : Fin 2 → Finset (Fin 3) → ℝ := fun _ S ↦ ∑ e ∈ S, if e = (0 : Fin 3) then 10 else 0
  let Q : Fin 2 → ℝ := binaryPrior (1 / 2)
  let S_star : Finset (Fin 3) := {0}
  have hf_poly : ∀ i, IsPolymatroidFn (f i) := fun i ↦
    isPolymatroidFn_finsetSum fun e ↦ by split_ifs <;> norm_num
  have hQ : IsProbDist Q := isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hQ_sum : Q 0 + Q 1 = 1 := binaryPrior_zero_add_one (1 / 2)
  have hf_eval : ∀ (i : Fin 2) (S : Finset (Fin 3)),
      f i S = if (0 : Fin 3) ∈ S then 10 else 0 := fun i S ↦ by
    dsimp only [f]
    by_cases h0 : (0 : Fin 3) ∈ S <;> simp [h0]
  have hG_eval : ∀ S : Finset (Fin 3),
      robustObj f Q 10 S = if (0 : Fin 3) ∈ S then 10 else 0 := fun S ↦ by
    rw [robustObj_apply, Fin.sum_univ_two]
    simp_rw [hf_eval]
    split_ifs
    · have hsum : Q 0 * Real.exp (-10 / 10) + Q 1 * Real.exp (-10 / 10) = Real.exp (-1) := by
        calc
          Q 0 * Real.exp (-10 / 10) + Q 1 * Real.exp (-10 / 10)
              = (Q 0 + Q 1) * Real.exp (-1) := by norm_num; ring
          _ = Real.exp (-1) := by rw [hQ_sum, one_mul]
      rw [hsum, Real.log_exp]
      ring
    · have hsum : Q 0 * Real.exp (-0 / 10) + Q 1 * Real.exp (-0 / 10) = 1 := by
        simp [hQ_sum]
      rw [hsum, Real.log_one, mul_zero]
  have h_eval : robustAtomSum f Q 10 S_star = 1 - Real.exp (-1) := by
    rw [robustAtomSum_apply, Fin.sum_univ_two]
    simp_rw [hf_eval]
    have h0 : (0 : Fin 3) ∈ S_star := by simp [S_star]
    simp only [h0, ite_true, show (-10 : ℝ) / 10 = -1 by norm_num, ← add_mul, hQ_sum, one_mul]
  have hG_star : robustObj f Q 10 S_star = 10 := by
    have h0 : (0 : Fin 3) ∈ S_star := by simp [S_star]
    rw [hG_eval S_star]
    simp [h0]
  have he_gt2 : 2 < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have he_lt4 : Real.exp 1 < 4 := by
    have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
      linarith [Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)]
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos (1 / 2)
    have hinv : (Real.exp (1 / 2))⁻¹ = Real.exp (-1 / 2) := by
      rw [← Real.exp_neg]; ring_nf
    rw [← hinv] at hhalf
    have hexp_half_lt : Real.exp (1 / 2) < 2 := by
      have h1 := (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) hpos).mp hhalf
      linarith
    have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  have hlog_lb : ((Finset.univ : Finset (Fin 3)).card : ℝ) / (1 : ℕ) *
      Real.log (1 / (4 / 5 : ℝ)) ≤ (1 : ℕ) := by
    have hpow : (5 / 4 : ℝ) ^ 3 < Real.exp 1 := by linarith [show (5 / 4 : ℝ) ^ 3 < 2 by norm_num]
    have hlog_lt : Real.log ((5 / 4 : ℝ) ^ 3) < 1 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr hpow
    rw [Real.log_pow] at hlog_lt
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one, div_one, one_div,
      inv_div]
    exact hlog_lt.le
  have hS_max : ∀ S ⊆ Finset.univ, S.card ≤ 1 → robustObj f Q 10 S ≤ robustObj f Q 10 S_star :=
    fun S _ _ ↦ by
      rw [hG_eval S, hG_star]
      split_ifs <;> norm_num
  have hden : 0 < 1 - robustAtomSum f Q 10 S_star := by
    rw [h_eval, sub_sub_cancel]
    exact Real.exp_pos (-1)
  refine ⟨f, Q, S_star, hf_poly, hQ, hlog_lb, Finset.subset_univ _, by simp [S_star], hS_max,
    hden, fun score ↦ ?_⟩
  have hexp_eq :
      stochasticGreedyExpected (robustObj f Q 10) score Finset.univ 1 1 = 10 / 3 := by
    rw [stochasticGreedyExpected_def, stochasticGreedyPMF_succ, stochasticGreedyPMF_zero,
      PMF.pure_bind, expect_stochasticGreedyStepPMF]
    have hsdiff : (Finset.univ : Finset (Fin 3)) \ ∅ = Finset.univ := Finset.sdiff_empty
    have hmin1 : min 1 ((Finset.univ : Finset (Fin 3)).card) = 1 := by decide
    have hpow1 : (Finset.univ : Finset (Fin 3)).powersetCard 1 = {{0}, {1}, {2}} := by decide
    have hstep_sing : ∀ e : Fin 3, greedyPoolStep score {e} ∅ = {e} := fun e ↦ by
      obtain ⟨m, hm, hstep, _⟩ := exists_mem_greedyPoolStep (score := score) (S := ∅)
        (Finset.singleton_nonempty e)
      rw [Finset.mem_singleton.mp hm] at hstep
      simpa using hstep
    rw [hsdiff, hmin1, hpow1]
    have hc : ({{0}, {1}, {2}} : Finset (Finset (Fin 3))).card = 3 := by decide
    have hsum : (∑ R ∈ ({{0}, {1}, {2}} : Finset (Finset (Fin 3))),
        robustObj f Q 10 (greedyPoolStep score R ∅)) = 10 := by
      have h01 : ({0} : Finset (Fin 3)) ∉ ({{1}, {2}} : Finset (Finset (Fin 3))) := by decide
      have h12 : ({1} : Finset (Fin 3)) ∉ ({({2} : Finset (Fin 3))} : Finset (Finset (Fin 3))) := by
        decide
      rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton, hstep_sing 0,
        hstep_sing 1, hstep_sing 2, hG_eval {0}, hG_eval {1}, hG_eval {2}]
      norm_num
    rw [hsum, hc]
    norm_num
  have hfrac : robustAtomSum f Q 10 S_star / (1 - robustAtomSum f Q 10 S_star) =
      Real.exp 1 - 1 := by
    rw [h_eval, sub_sub_cancel, sub_div, div_self (Real.exp_pos (-1)).ne', one_div,
      ← Real.exp_neg, neg_neg]
  have hinv_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hinv_gt : 1 / 4 < Real.exp (-1) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    linarith
  have h1e_eq : 1 / Real.exp 1 = Real.exp (-1) := by rw [one_div, Real.exp_neg]
  have hunscaled : stochasticGreedyExpected (robustObj f Q 10) score Finset.univ 1 1 <
      robustObj f Q 10 S_star -
        (1 / Real.exp 1 + 4 / 5) *
          (robustAtomSum f Q 10 S_star / (1 - robustAtomSum f Q 10 S_star)) := by
    rw [hexp_eq, hG_star, hfrac, h1e_eq]
    have hprod_lt : (Real.exp (-1) + 4 / 5) * (Real.exp 1 - 1) < (1 / 2 + 4 / 5) * (4 - 1) :=
      mul_lt_mul' (by linarith) (by linarith) (by linarith) (by positivity)
    linarith
  have hscaled : robustObj f Q 10 S_star -
      (1 / Real.exp 1 + 4 / 5) *
        (10 * robustAtomSum f Q 10 S_star / (1 - robustAtomSum f Q 10 S_star)) ≤
      stochasticGreedyExpected (robustObj f Q 10) score Finset.univ 1 1 := by
    rw [hexp_eq, hG_star, mul_div_assoc, hfrac, h1e_eq]
    have hprod_ge : (1 / 4 + 4 / 5) * (10 * (2 - 1)) ≤
        (Real.exp (-1) + 4 / 5) * (10 * (Real.exp 1 - 1)) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by positivity)
    linarith
  exact ⟨hexp_eq, hunscaled, hscaled⟩

end UnscaledTheorem3Erratum

/-! ### Online geometric weights discrepancy (`main.tex:643`) -/

section OnlineWeightsErratum

/-- Exact closed-form sum of the unnormalized geometric weights `onlinePaperWeights tw gamma`:
`∑ t : Fin tw, (1 - gamma) * gamma ^ (tw - (t.val + 1)) = 1 - gamma ^ tw`. -/
theorem sum_onlinePaperWeights (tw : ℕ) (gamma : ℝ) :
    ∑ t : Fin tw, onlinePaperWeights tw gamma t = 1 - gamma ^ tw := by
  induction tw with
  | zero => simp
  | succ tw ih =>
    rw [Fin.sum_univ_succ, onlinePaperWeights_def]
    have htail : (∑ j : Fin tw, onlinePaperWeights (tw + 1) gamma j.succ) =
        ∑ j : Fin tw, onlinePaperWeights tw gamma j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [onlinePaperWeights_def, onlinePaperWeights_def, Fin.val_succ, Nat.add_sub_add_right]
    rw [htail, ih, Fin.val_zero, zero_add, Nat.add_sub_cancel]
    ring

/-- Whenever `0 < gamma`, the unnormalized weights `onlinePaperWeights tw gamma` do not sum to
`1` and hence fail `IsProbDist` for every `tw : ℕ`. -/
theorem not_isProbDist_onlinePaperWeights {tw : ℕ} {gamma : ℝ} (hgamma : 0 < gamma) :
    ¬ IsProbDist (onlinePaperWeights tw gamma) := by
  intro hP
  have hsum := hP.sum_eq_one
  rw [sum_onlinePaperWeights] at hsum
  apply pow_ne_zero tw hgamma.ne'
  linarith

/-- Concrete witness at `tw = 2`, `gamma = 1/2`: `onlinePaperWeights 2 (1/2)` sums to `3/4 ≠ 1`. -/
theorem onlinePaperWeights_counterexample_fin_two :
    (∑ t : Fin 2, onlinePaperWeights 2 (1 / 2) t = 3 / 4) ∧
      ¬ IsProbDist (onlinePaperWeights 2 (1 / 2)) := by
  refine ⟨?_, not_isProbDist_onlinePaperWeights (by norm_num)⟩
  rw [sum_onlinePaperWeights]
  norm_num

end OnlineWeightsErratum

/-! ### Algorithm 1 midpoint discrepancy (`main.tex:216`) and midpoint repair -/

section MidpointErratum

/-- Whenever `kM ≤ 3 * km`, the difference midpoint `saturateWrongMidpoint km kM = (kM - km) / 2`
fails to exceed `km`, stagnating at `km` (when `kM = 3 * km`) or falling below `km` (when
`kM < 3 * km`). -/
theorem saturateWrongMidpoint_le_left {km kM : ℝ} (hle : kM ≤ 3 * km) :
    saturateWrongMidpoint km kM ≤ km := by
  rw [saturateWrongMidpoint_def]
  linarith

/-- Explicit difference-midpoint counterexamples: `saturateWrongMidpoint 1 3 = 1` stagnates at
`km = 1`, and `saturateWrongMidpoint 2 3 = 1/2 < 2` exits the interval `[2, 3]`. -/
theorem saturateWrongMidpoint_counterexample :
    saturateWrongMidpoint 1 3 = 1 ∧
      saturateWrongMidpoint 2 3 = 1 / 2 ∧ saturateWrongMidpoint 2 3 < 2 := by
  rw [saturateWrongMidpoint_def, saturateWrongMidpoint_def]
  norm_num

/-- Whenever `km < kM`, the corrected midpoint `saturateMidpoint km kM` lies strictly inside the
open search interval `Set.Ioo km kM`. -/
theorem saturateMidpoint_mem_Ioo {km kM : ℝ} (h : km < kM) :
    saturateMidpoint km kM ∈ Set.Ioo km kM := by
  rw [saturateMidpoint_def, Set.mem_Ioo]
  constructor <;> linarith

/-- The corrected midpoint `saturateMidpoint km kM` splits `[km, kM]` into two subintervals of
exact width `(kM - km) / 2`. -/
theorem saturateMidpoint_halves_width (km kM : ℝ) :
    saturateMidpoint km kM - km = (kM - km) / 2 ∧
      kM - saturateMidpoint km kM = (kM - km) / 2 := by
  rw [saturateMidpoint_def]
  constructor <;> ring

end MidpointErratum

/-! ### Zero-weight support discrepancies (`main.tex:398, 403`) -/

section ZeroSupportErrata

/-- Counterexample refuting the support-unrestricted characterization of `gibbsDist f Q lam S = Q`:
for `Q = ![1, 0]` and the normalized monotone submodular tasks `f i S = ∑ e ∈ S, 1_{e = i}` on
`Fin 2`, at `S = {0}` we have `f 0 S ≠ f 1 S`, yet `gibbsDist f Q lam S = Q` for every finite
`lam > 0`. -/
theorem exists_gibbsDist_eq_ref_distinct_tasks :
    ∃ (f : Fin 2 → Finset (Fin 2) → ℝ) (Q : Fin 2 → ℝ) (S : Finset (Fin 2)),
      (∀ i, IsPolymatroidFn (f i)) ∧ IsProbDist Q ∧ S.card ≤ 1 ∧ f 0 S ≠ f 1 S ∧
      ∀ {lam : ℝ}, 0 < lam → gibbsDist f Q lam S = Q := by
  let Q : Fin 2 → ℝ := binaryPrior 1
  let S : Finset (Fin 2) := {0}
  have hQ : IsProbDist Q := isProbDist_binaryPrior zero_le_one le_rfl
  have hQ0 : Q 0 = 1 := binaryPrior_zero 1
  have hQ1 : Q 1 = 0 := by rw [show Q = binaryPrior 1 from rfl, binaryPrior_one]; norm_num
  refine ⟨twoTaskUnitCover, Q, S, isPolymatroidFn_twoTaskUnitCover, hQ, by simp [S], ?_,
    fun {lam} _ ↦ ?_⟩
  · rw [twoTaskUnitCover_zero_singleton, twoTaskUnitCover_one_singleton]; norm_num
  · ext i
    rw [gibbsDist_apply, Fin.sum_univ_two, hQ0, hQ1, zero_mul, add_zero, one_mul]
    fin_cases i
    · change Q 0 * Real.exp (-twoTaskUnitCover 0 S / lam) /
          Real.exp (-twoTaskUnitCover 0 S / lam) = Q 0
      rw [hQ0, one_mul, div_self (Real.exp_pos _).ne']
    · change Q 1 * Real.exp (-twoTaskUnitCover 1 S / lam) /
          Real.exp (-twoTaskUnitCover 0 S / lam) = Q 1
      rw [hQ1, zero_mul, zero_div]

/-- Counterexample refuting the unconstrained global-minimum limit as `lam → 0⁺`: for `Q = ![1, 0]`
and the same `Fin 2` tasks at `S = {0}`, `min_i f_i(S) = 0`, yet both `robustObj f Q lam S` and
the Gibbs expectation `∑ i, gibbsDist f Q lam S i * f i S` equal `1` identically for `lam > 0`
and hence converge to `1 ≠ 0` as `λ → 0⁺`. -/
theorem exists_robustObj_limit_ne_global_min :
    ∃ (f : Fin 2 → Finset (Fin 2) → ℝ) (Q : Fin 2 → ℝ) (S : Finset (Fin 2)),
      (∀ i, IsPolymatroidFn (f i)) ∧ IsProbDist Q ∧ S.card ≤ 1 ∧
      (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦ f i S) = 0 ∧
      Tendsto (fun lam ↦ robustObj f Q lam S) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun lam ↦ ∑ i : Fin 2, gibbsDist f Q lam S i * f i S) (𝓝[>] 0) (𝓝 1) := by
  let Q : Fin 2 → ℝ := binaryPrior 1
  let S : Finset (Fin 2) := {0}
  have hQ : IsProbDist Q := isProbDist_binaryPrior zero_le_one le_rfl
  have hQ0 : Q 0 = 1 := binaryPrior_zero 1
  have hQ1 : Q 1 = 0 := by rw [show Q = binaryPrior 1 from rfl, binaryPrior_one]; norm_num
  have hmin : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦ twoTaskUnitCover i S) =
      0 := by
    rw [inf'_univ_fin_two, twoTaskUnitCover_zero_singleton, twoTaskUnitCover_one_singleton]
    norm_num
  have hrob : ∀ lam : ℝ, 0 < lam → robustObj twoTaskUnitCover Q lam S = 1 := fun lam hlam ↦ by
    rw [robustObj_apply, Fin.sum_univ_two, hQ0, hQ1, twoTaskUnitCover_zero_singleton, zero_mul,
      add_zero, one_mul, Real.log_exp]
    field_simp [hlam.ne']
  have hgibbs : ∀ lam : ℝ, 0 < lam →
      ∑ i : Fin 2, gibbsDist twoTaskUnitCover Q lam S i * twoTaskUnitCover i S = 1 :=
    fun lam _ ↦ by
      rw [Fin.sum_univ_two, gibbsDist_apply, gibbsDist_apply, Fin.sum_univ_two, hQ0, hQ1,
        twoTaskUnitCover_zero_singleton, twoTaskUnitCover_one_singleton]
      simp
  refine ⟨twoTaskUnitCover, Q, S, isPolymatroidFn_twoTaskUnitCover, hQ, by simp [S], hmin, ?_, ?_⟩
  · exact tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun lam hlam ↦ (hrob lam hlam).symm)
  · exact tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun lam hlam ↦ (hgibbs lam hlam).symm)

end ZeroSupportErrata

/-! ### Proof-step zero-marginal remark (`main.tex:564`) and large-radius KKT solvability -/

section ProofStepAndRadiusErrata

/-- Counterexample clarifying `main.tex:564`: a normalized monotone submodular (hence weak
submodular, `wsc f Finset.univ ≤ 1 < ⊤`) function can have `marginalReturn f e S = 0` (e.g., on
a dummy element `e = 1` for `f S = ∑ a ∈ S, 1_{a = 0}`), because `marginalReturn f e T = 0`
simultaneously across all `T ⊇ S`, yielding `0 / 0 = 0 ≤ 1` rather than `∞`. -/
theorem exists_weakSubmodular_zero_marginal_witness :
    ∃ (f : Finset (Fin 2) → ℝ) (S : Finset (Fin 2)) (e : Fin 2),
      IsPolymatroidFn f ∧ IsWeakSubmodular f Finset.univ ∧ wsc f Finset.univ ≤ 1 ∧
      e ∉ S ∧ marginalReturn f e S = 0 := by
  let f := twoTaskUnitCover 0
  have hf_poly : IsPolymatroidFn f := isPolymatroidFn_twoTaskUnitCover 0
  have hf_wsc : wsc f Finset.univ ≤ 1 :=
    (wsc_univ_le_one_iff_isSubmodular hf_poly.monotone).mpr hf_poly.submodular
  have hf_weak : IsWeakSubmodular f Finset.univ :=
    ⟨hf_poly.monotone, hf_wsc.trans_lt ENNReal.one_lt_top⟩
  refine ⟨f, ∅, 1, hf_poly, hf_weak, hf_wsc, by simp, ?_⟩
  simp [f, twoTaskUnitCover, marginalReturn_def]

/-- Counterexample clarifying `\eqref{eq:therelation}` (`main.tex:601–613`): for the 2-task
unit-coverage family with `Q = ![1/2, 1/2]` and `S = {0}`, we have `-log Q_min = log 2 < 1`, so
for radius `R = 1`, every finite `λ > 0` satisfies `finKlDiv (gibbsDist f Q lam S) Q < 1` and
`hardKlDualDeriv f Q 1 S lam ≠ 0` — `\eqref{eq:therelation}` has no finite positive root `λ*`,
and the dual supremum is attained in the boundary limit `λ → 0⁺`. -/
theorem exists_no_finite_lam_for_large_radius :
    ∃ (f : Fin 2 → Finset (Fin 2) → ℝ) (Q : Fin 2 → ℝ) (S : Finset (Fin 2)),
      (∀ i, IsPolymatroidFn (f i)) ∧ IsProbDist Q ∧
      ∀ {lam : ℝ}, 0 < lam →
        finKlDiv (gibbsDist f Q lam S) Q < 1 ∧ hardKlDualDeriv f Q 1 S lam ≠ 0 := by
  let Q : Fin 2 → ℝ := binaryPrior (1 / 2)
  let S : Finset (Fin 2) := {0}
  have hQ : IsProbDist Q := isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hQ0 : Q 0 = 1 / 2 := binaryPrior_zero (1 / 2)
  have hQ1 : Q 1 = 1 / 2 := by
    rw [show Q = binaryPrior (1 / 2) from rfl, binaryPrior_one]; norm_num
  have hnc : ∃ i j : Fin 2, 0 < Q i ∧ 0 < Q j ∧ twoTaskUnitCover i S ≠ twoTaskUnitCover j S := by
    refine ⟨0, 1, by linarith, by linarith, ?_⟩
    rw [twoTaskUnitCover_zero_singleton, twoTaskUnitCover_one_singleton]
    norm_num
  have hQpos : ∀ i : Fin 2, 0 < Q i := by
    intro i
    fin_cases i
    · change 0 < Q 0; linarith
    · change 0 < Q 1; linarith
  have hm_val : sInf ((fun j : Fin 2 ↦ twoTaskUnitCover j S) '' {j : Fin 2 | 0 < Q j}) = 0 := by
    rw [supportMin_eq_univ_inf' twoTaskUnitCover hQpos S,
      inf'_univ_fin_two, twoTaskUnitCover_zero_singleton, twoTaskUnitCover_one_singleton]
    norm_num
  have hqMin_val :
      (∑ j : Fin 2, {k : Fin 2 | twoTaskUnitCover k S =
        sInf ((fun j : Fin 2 ↦ twoTaskUnitCover j S) '' {j : Fin 2 | 0 < Q j})}.indicator Q j) =
        1 / 2 := by
    rw [hm_val, Fin.sum_univ_two,
      Set.indicator_of_notMem (by
        change twoTaskUnitCover 0 S ≠ 0
        rw [show S = {0} from rfl, twoTaskUnitCover_zero_singleton]; norm_num),
      Set.indicator_of_mem (by
        change twoTaskUnitCover 1 S = 0
        rw [show S = {0} from rfl, twoTaskUnitCover_one_singleton]),
      zero_add, hQ1]
  have hlog2 : -Real.log (1 / 2 : ℝ) < 1 := by
    rw [one_div, Real.log_inv, neg_neg]
    exact (Real.log_lt_iff_lt_exp zero_lt_two).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  refine ⟨twoTaskUnitCover, Q, S, isPolymatroidFn_twoTaskUnitCover, hQ, fun {lam} hlam ↦ ?_⟩
  have hlt := finKlDiv_gibbsDist_lt_neg_log_qMinMass twoTaskUnitCover hQ S hnc hlam
  dsimp only at hlt
  rw [hqMin_val] at hlt
  have hkl_lt : finKlDiv (gibbsDist twoTaskUnitCover Q lam S) Q < 1 := hlt.trans hlog2
  have hderiv : hardKlDualDeriv twoTaskUnitCover Q 1 S lam ≠ 0 := by
    rw [hardKlDualDeriv_eq_sub_finKlDiv twoTaskUnitCover hQ 1 hlam.ne' S]
    linarith
  exact ⟨hkl_lt, hderiv⟩

end ProofStepAndRadiusErrata

end Papers.arxiv_2404_03759
