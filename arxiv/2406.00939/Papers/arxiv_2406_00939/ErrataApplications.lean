module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinchun Yu, Shuangqing Wei, Xiao-Ping
   Zhang, "Bounds on f-Divergences between Distributions within Generalized
   Quasi-$\varepsilon$-Neighborhood", arXiv:2406.00939 (v1), https://arxiv.org/abs/2406.00939.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2406_00939.GoodnessOfFit

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Verified Source Discrepancies, Part 2: Sections IV.B–VI (`arXiv:2406.00939v1`)

Machine-checked counterexamples on genuine probability measures (`Bool`, finite categorical spaces,
and general measurable spaces) and genuine `IsD2Generator` generators demonstrating discrepancies
5–10 in Yu–Wei–Zhang (`arXiv:2406.00939v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`); discrepancies 1–4 appear in `Errata.lean`.

## Source correspondence

* `arXiv:2406.00939`
  `Bounds_on_f-Divergences_between_Distributions_within_Generalized_Quasi--Neighborhood.tex`
  (compiled lines 1384–2418):
  5. Section IV.B convex-combination neighborhood (`lines 1384, 1406, 1410, 1414`): missing
     `λ ^ 2` factor in the leading `χ²` term, measure swap `P` vs `Q` in Markov's inequality, and
     ratio `λ^2 χ²(P ‖ Q) / χ²((1 - λ) Q + λ P ‖ Q) = 1` violating `cTilde < 1`.
  6. Section V.A.1 (`line 1662`): missing square on `φ(1 + M ε) - φ(1 - m ε)` in the comparison
     with the Sason–Verdú linear reverse-Pinsker bound.
  7. Section V.A.5 (`lines 1865, 1873, 1878–1879`): `g₂'''(θ) = 0` (not `< 0`) and invalid
     `(log₂ e) / 6` factor in `c₂` weakening the `χ² / KL` lower bound.
  8. Section V.A.6 (`lines 1917, 1930, 1949`): `(1 + M ε)^{3 - α}` instead of
     `(1 - m ε)^{3 - α}` in `gammaInf` and `cBar₁` for `0 < α < 2`, `α ≠ 1`.
  9. Section V.B (`lines 2300, 2339`): vacuous sample-size inequality and invalid rate bound at
     `c = 1` when `k < m`.
  10. Section VI (`lines 2409–2418`): `min_i n p_i → ∞` alone is insufficient for asymptotic
      normality of general normalized `f`-divergences without `k_r^2 = o(min_i n_r p_{r,i})`.
-/

@[expose] public section

namespace Papers.arxiv_2406_00939

open Convexity Filter MeasureTheory ProbabilityTheory Real Set Statistics TauCeti.Probability
open scoped ENNReal NNReal Topology BigOperators

/-! ### Shared Helpers for Counterexamples -/

section Helpers

private lemma isD2Generator_sub_one_sq :
    let g : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    IsD2Generator g ∧ deriv g 1 = 0 ∧ iteratedDeriv 2 g 1 = 2 ∧
      ∀ θ : ℝ, iteratedDeriv 3 g θ = 0 := by
  intro g
  have hcvx : ConvexOn ℝ (Set.Ioi 0) g := by
    refine ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
      (mem_univ (x - 1)) (mem_univ (y - 1)) ha hb hab
    simp only [smul_eq_mul] at h ⊢; dsimp only [g]
    rwa [show a * (x - 1) + b * (y - 1) = a * x + b * y - 1 by linear_combination -1 * hab] at h
  have hd1 : deriv g = fun t : ℝ ↦ 2 * (t - 1) := funext fun t ↦ by simp [g]
  have hd2 : deriv (deriv g) = fun _ : ℝ ↦ 2 := funext fun t ↦ by rw [hd1]; simp
  refine ⟨⟨hcvx, by norm_num [g], (by fun_prop : ContDiff ℝ 3 g).contDiffOn⟩,
    by rw [hd1]; norm_num, by rw [iteratedDeriv_succ, iteratedDeriv_one, hd2],
    fun θ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2]; simp⟩

private lemma isD2Generator_klBase2 :
    let g : ℝ → ℝ := fun t ↦ t * (Real.log t / Real.log 2)
    IsD2Generator g ∧ deriv g 1 = (Real.log 2)⁻¹ := by
  intro g
  have hlog2_nn : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_nonneg (by norm_num))
  have hcvx : ConvexOn ℝ (Set.Ioi 0) g :=
    ((convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)).smul hlog2_nn).congr
      fun t _ ↦ by dsimp [g]; ring
  have hcd : ContDiffOn ℝ 3 g (Set.Ioi 0) := fun t ht ↦
    (contDiffAt_id.mul ((contDiffAt_id.log (ne_of_gt ht)).div_const _)).contDiffWithinAt
  have hd1 : HasDerivAt g ((Real.log 1 + 1) / Real.log 2) 1 := by
    rw [show g = fun x ↦ (x * Real.log x) / Real.log 2 from funext fun x ↦ by dsimp [g]; ring]
    exact (hasDerivAt_mul_log one_ne_zero).div_const (Real.log 2)
  exact ⟨⟨hcvx, by simp [g], hcd⟩, by simpa using hd1.deriv⟩

private lemma bernoulli_eval_true (p : unitInterval) :
    (bernoulliMeasure true false p).real {true} = (p : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)

private lemma bernoulli_eval_false (p : unitInterval) :
    (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) :=
  bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl

private lemma bernoulli_pos {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (b : Bool) : bernoulliMeasure true false p {b} ≠ 0 := by
  intro h0
  have hreal : (bernoulliMeasure true false p).real {b} = 0 := by simp [Measure.real, h0]
  cases b <;> [rw [bernoulli_eval_false] at hreal; rw [bernoulli_eval_true] at hreal] <;>
    linarith

private lemma bernoulli_ac_and_chiSq {p q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    bernoulliMeasure true false p ≪ bernoulliMeasure true false q ∧
      InformationTheory.chiSqDiv (bernoulliMeasure true false p)
        (bernoulliMeasure true false q) ≠ ⊤ ∧
      ∀ b : Bool,
        ((bernoulliMeasure true false p).rnDeriv (bernoulliMeasure true false q) b).toReal =
          (bernoulliMeasure true false p).real {b} /
            (bernoulliMeasure true false q).real {b} := by
  have hPQ : bernoulliMeasure true false p ≪ bernoulliMeasure true false q :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero (bernoulli_pos hq0 hq1)
  have hchi : InformationTheory.chiSqDiv (bernoulliMeasure true false p)
      (bernoulliMeasure true false q) ≠ ⊤ := by
    rw [InformationTheory.chiSqDiv_of_ac hPQ, lintegral_fintype]
    exact ENNReal.sum_ne_top.mpr fun _ _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  refine ⟨hPQ, hchi, fun b ↦ ?_⟩
  rw [Measure.rnDeriv_eq_measure_singleton_div (bernoulli_pos hq0 hq1 b)
    (measure_ne_top _ {b}), ENNReal.toReal_div]; rfl

private lemma fDiv_fintype_eq_sum {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {g : ℝ → ℝ} (hg : IsD2Generator g)
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (hPQ : P₁ ≪ P₀) (hr_pos : ∀ x : Ω, 0 < (P₁.rnDeriv P₀ x).toReal) :
    InformationTheory.fDiv g P₁ P₀ ≠ ⊤ ∧
      (InformationTheory.fDiv g P₁ P₀).toReal =
        ∑ x : Ω, P₀.real {x} * (g (P₁.rnDeriv P₀ x).toReal -
          deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1)) := by
  have hfin : InformationTheory.fDiv g P₁ P₀ ≠ ⊤ := by
    rw [fDiv_eq_lintegral_ofReal_sub_deriv hg hPQ (Or.inr (ae_of_all _ hr_pos)), lintegral_fintype]
    exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)
  refine ⟨hfin, ?_⟩
  rw [fDiv_toReal_eq_integral_sub_deriv hg hfin hPQ (Or.inr (ae_of_all _ hr_pos)),
    integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [smul_eq_mul]

private lemma bernoulli_local_setup (ε m M : ℝ) {p q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    (hbf : -m ≤ ε⁻¹ * ((1 - (p : ℝ)) / (1 - (q : ℝ)) - 1) ∧
      ε⁻¹ * ((1 - (p : ℝ)) / (1 - (q : ℝ)) - 1) ≤ M)
    (hbt : -m ≤ ε⁻¹ * ((p : ℝ) / (q : ℝ) - 1) ∧ ε⁻¹ * ((p : ℝ) / (q : ℝ) - 1) ≤ M) :
    IsInLocalQuasiEps ε m M (bernoulliMeasure true false p) (bernoulliMeasure true false q) ∧
      ((bernoulliMeasure true false p).rnDeriv
        (bernoulliMeasure true false q) false).toReal = (1 - (p : ℝ)) / (1 - (q : ℝ)) ∧
      ((bernoulliMeasure true false p).rnDeriv
        (bernoulliMeasure true false q) true).toReal = (p : ℝ) / (q : ℝ) := by
  obtain ⟨hPQ, hchi, hrn⟩ := bernoulli_ac_and_chiSq (p := p) (q := q) hq0 hq1
  have hrf : ((bernoulliMeasure true false p).rnDeriv
      (bernoulliMeasure true false q) false).toReal = (1 - (p : ℝ)) / (1 - (q : ℝ)) := by
    rw [hrn false, bernoulli_eval_false, bernoulli_eval_false]
  have hrt : ((bernoulliMeasure true false p).rnDeriv
      (bernoulliMeasure true false q) true).toReal = (p : ℝ) / (q : ℝ) := by
    rw [hrn true, bernoulli_eval_true, bernoulli_eval_true]
  refine ⟨⟨hε, hm, hM, hPQ, hchi, ae_of_all _ fun b ↦ ?_⟩, hrf, hrt⟩
  cases b <;> rw [relPerturb_def] <;> [rw [hrf]; rw [hrt]] <;> [exact hbf; exact hbt]

end Helpers

/-! ### Erratum 5: Section IV.B Convex-Combination Neighborhood -/

section ErratumFive

/-- Disproof of the Section IV.B mixture expansion omitting the `λ ^ 2` factor in the leading
`χ²` term: on `Bool` with `Q = Ber(1/2)`, `P = Ber(1)`, and `g(t) = (t - 1)^2` (`g''(1) = 2`),
for every `λ ∈ (0, 1)` one has `D_g((1 - λ) Q + λ P ‖ Q) = λ ^ 2` rather than `χ²(P ‖ Q) = 1`,
so `D_g((1 - λ) Q + λ P ‖ Q) - (g''(1) / 2) χ²(P ‖ Q) = λ ^ 2 - 1` does not vanish as `λ → 0⁺`. -/
theorem erratum_sec4b_mixture_missing_lam_sq :
    ∃ (P Q : Measure Bool) (g : ℝ → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ IsD2Generator g ∧
      0 < iteratedDeriv 2 g 1 ∧ P ≪ Q ∧ InformationTheory.chiSqDiv P Q ≠ ⊤ ∧
      0 < chiSqDivReal P Q ∧
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        (InformationTheory.fDiv g
          ((ENNReal.ofReal (1 - lam)) • Q + (ENNReal.ofReal lam) • P) Q).toReal = lam ^ 2 ∧
        (InformationTheory.fDiv g
            ((ENNReal.ofReal (1 - lam)) • Q + (ENNReal.ofReal lam) • P) Q).toReal -
          (iteratedDeriv 2 g 1 / 2) * chiSqDivReal P Q = lam ^ 2 - 1 := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let Q := bernoulliMeasure true false q; let P := bernoulliMeasure true false 1
  let g : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
  obtain ⟨hg_d2, _, hg2_1, _⟩ := isD2Generator_sub_one_sq
  obtain ⟨hPQ, hchi, hrn⟩ := bernoulli_ac_and_chiSq (p := 1) (q := q) (by norm_num) (by norm_num)
  have hchi_eq : chiSqDivReal P Q = 1 := by
    rw [chiSqDivReal_eq_integral_of_ac hchi, integral_fintype Integrable.of_finite,
      Fintype.sum_bool, smul_eq_mul, smul_eq_mul, hrn false, hrn true,
      bernoulli_eval_false, bernoulli_eval_false, bernoulli_eval_true, bernoulli_eval_true]
    norm_num [P, q]
  refine ⟨P, Q, g, inferInstance, inferInstance, hg_d2, by rw [hg2_1]; norm_num,
    hPQ, hchi, by linarith, fun lam hlam ↦ ?_⟩
  let r : unitInterval := ⟨(1 + lam) / 2, by linarith [hlam.1], by linarith [hlam.2]⟩
  let P_lam : Measure Bool := (ENNReal.ofReal (1 - lam)) • Q + (ENNReal.ofReal lam) • P
  have hP_eq : P_lam = bernoulliMeasure true false r := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    simp only [P_lam, add_apply, smul_apply, smul_eq_mul]
    rw [← ofReal_measureReal (μ := Q), ← ofReal_measureReal (μ := P),
      ← ofReal_measureReal (μ := bernoulliMeasure true false r),
      ← ENNReal.ofReal_mul (by linarith [hlam.2]), ← ENNReal.ofReal_mul hlam.1.le,
      ← ENNReal.ofReal_add (mul_nonneg (by linarith [hlam.2]) measureReal_nonneg)
        (mul_nonneg hlam.1.le measureReal_nonneg)]
    congr 1
    cases b <;> [simp only [Q, P, bernoulli_eval_false];
      simp only [Q, P, bernoulli_eval_true]] <;> norm_num [q, r] <;> ring
  have hP_prob : IsProbabilityMeasure P_lam := by rw [hP_eq]; infer_instance
  obtain ⟨_, hchi_l, hrn_l⟩ := bernoulli_ac_and_chiSq (p := r) (q := q) (by norm_num) (by norm_num)
  rw [show (bernoulliMeasure true false r : Measure Bool) = P_lam from hP_eq.symm] at hchi_l hrn_l
  have hf_val : (InformationTheory.fDiv g P_lam Q).toReal = lam ^ 2 := by
    rw [← chiSqDivReal_eq_toReal_fDiv_sub_one_sq, chiSqDivReal_eq_integral_of_ac hchi_l,
      integral_fintype Integrable.of_finite, Fintype.sum_bool, smul_eq_mul, smul_eq_mul,
      hrn_l false, hrn_l true, hP_eq, bernoulli_eval_false, bernoulli_eval_false,
      bernoulli_eval_true, bernoulli_eval_true]
    norm_num [q, r]; ring
  exact ⟨hf_val, by rw [hf_val, hg2_1, hchi_eq]; ring⟩

/-- Disproof of the Section IV.B Markov-inequality measure swap writing `P` instead of `Q`: on
`Bool` with `Q = Ber(1/100)`, `P = Ber(99/100)`, `λ = 1/100`, `ε = 1/2`, `γ' = 1`, and
`S = {false}`, one has `Sᶜ ⊆ {x | |(dP/dQ)(x) - 1| > γ' ε / λ}`, yet
`χ²(P ‖ Q) < (γ'^2 ε^2 / λ^2) P{|dP/dQ - 1| > γ' ε / λ}` and
`λ^2 χ²(P ‖ Q) / (γ'^2 ε^2) < P(Sᶜ)`. -/
theorem erratum_sec4b_markov_measure_swap :
    ∃ (P Q : Measure Bool) (S : Set Bool) (lam ε γ' : ℝ),
      0 < lam ∧ lam < 1 ∧ 0 < ε ∧ 0 < γ' ∧
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      P ≪ Q ∧ InformationTheory.chiSqDiv P Q ≠ ⊤ ∧
      Sᶜ ⊆ {x : Bool | γ' * ε / lam < |(P.rnDeriv Q x).toReal - 1|} ∧
      chiSqDivReal P Q <
        (γ' ^ 2 * ε ^ 2 / lam ^ 2) *
          P.real {x : Bool | γ' * ε / lam < |(P.rnDeriv Q x).toReal - 1|} ∧
      lam ^ 2 * chiSqDivReal P Q / (γ' ^ 2 * ε ^ 2) < P.real Sᶜ := by
  let q : unitInterval := ⟨1 / 100, by norm_num, by norm_num⟩
  let p : unitInterval := ⟨99 / 100, by norm_num, by norm_num⟩
  let Q := bernoulliMeasure true false q; let P := bernoulliMeasure true false p
  let S : Set Bool := {false}
  obtain ⟨hPQ, hchi, hrn⟩ := bernoulli_ac_and_chiSq (p := p) (q := q) (by norm_num) (by norm_num)
  have hrf : (P.rnDeriv Q false).toReal = 1 / 99 := by
    rw [hrn false, bernoulli_eval_false, bernoulli_eval_false]; norm_num [p, q]
  have hrt : (P.rnDeriv Q true).toReal = 99 := by
    rw [hrn true, bernoulli_eval_true, bernoulli_eval_true]; norm_num [p, q]
  have hchi_eq : chiSqDivReal P Q = 9604 / 99 := by
    rw [chiSqDivReal_eq_integral_of_ac hchi, integral_fintype Integrable.of_finite,
      Fintype.sum_bool, smul_eq_mul, smul_eq_mul, bernoulli_eval_false, bernoulli_eval_true,
      hrf, hrt]
    norm_num [q]
  have hset_eq : {x : Bool | (1 : ℝ) * (1 / 2) / (1 / 100) < |(P.rnDeriv Q x).toReal - 1|} =
      {true} := by
    ext b; cases b <;> simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.false_eq_true]
    · rw [hrf]; norm_num
    · rw [hrt]; norm_num
  have hSc : Sᶜ = {true} := by ext b; cases b <;> simp [S]
  have hP_true : P.real {true} = 99 / 100 := by rw [bernoulli_eval_true]
  refine ⟨P, Q, S, 1 / 100, 1 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    inferInstance, inferInstance, hPQ, hchi, by rw [hSc, hset_eq], ?_, ?_⟩
  · rw [hset_eq, hP_true, hchi_eq]; norm_num
  · rw [hSc, hP_true, hchi_eq]; norm_num

/-- Exact evaluation `λ^2 χ²(P ‖ Q) / χ²((1 - λ) Q + λ P ‖ Q) = 1` for every pair of probability
measures `P, Q` with `0 < χ²(P ‖ Q) < ∞` and every `λ ∈ (0, 1)`, refuting the claim that this
ratio can serve as `cTilde < 1` in Definition 1. -/
theorem erratum_sec4b_cTilde_equals_one {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hchi : InformationTheory.chiSqDiv P Q ≠ ⊤) (hchi_pos : 0 < chiSqDivReal P Q)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    lam ^ 2 * chiSqDivReal P Q /
        chiSqDivReal ((ENNReal.ofReal (1 - lam)) • Q + (ENNReal.ofReal lam) • P) Q = 1 ∧
      ¬ (lam ^ 2 * chiSqDivReal P Q /
          chiSqDivReal ((ENNReal.ofReal (1 - lam)) • Q + (ENNReal.ofReal lam) • P) Q < 1) := by
  obtain ⟨hPQ, hint⟩ := integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top hchi
  let c₀ : ℝ≥0 := ⟨1 - lam, by linarith⟩
  let c₁ : ℝ≥0 := ⟨lam, hlam0.le⟩
  let M : Measure Ω := c₀ • Q + c₁ • P
  have hM_eq : (ENNReal.ofReal (1 - lam)) • Q + (ENNReal.ofReal lam) • P = M := by
    rw [show ENNReal.ofReal (1 - lam) = (c₀ : ℝ≥0∞) from ENNReal.ofReal_eq_coe_nnreal (by linarith),
      show ENNReal.ofReal lam = (c₁ : ℝ≥0∞) from ENNReal.ofReal_eq_coe_nnreal hlam0.le]
    rfl
  have hMQ : M ≪ Q :=
    (Measure.AbsolutelyContinuous.rfl.smul_left _).add_left (hPQ.smul_left _)
  have hMrn : M.rnDeriv Q =ᵐ[Q] fun x ↦ (c₀ : ℝ≥0∞) + (c₁ : ℝ≥0∞) * P.rnDeriv Q x := by
    filter_upwards [Measure.rnDeriv_add' (c₀ • Q) (c₁ • P) Q,
      Measure.rnDeriv_smul_left' Q Q c₀, Measure.rnDeriv_smul_left' P Q c₁,
      Q.rnDeriv_self] with x hadd h0 h1 hself
    simp only [Pi.add_apply, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at hadd h0 h1
    dsimp only [M]
    change (((c₀ : ℝ≥0∞) • Q + (c₁ : ℝ≥0∞) • P).rnDeriv Q x) = _
    rw [hadd, h0, h1, hself, mul_one]
  have hsq_ae : (fun x ↦ ((M.rnDeriv Q x).toReal - 1) ^ 2) =ᵐ[Q]
      fun x ↦ lam ^ 2 * ((P.rnDeriv Q x).toReal - 1) ^ 2 := by
    filter_upwards [hMrn, P.rnDeriv_ne_top Q] with x hx hPtop
    have htoReal : (M.rnDeriv Q x).toReal = (1 - lam) + lam * (P.rnDeriv Q x).toReal := by
      rw [hx, ENNReal.toReal_add ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hPtop),
        ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
      rfl
    rw [htoReal]; ring
  have hint_M : Integrable (fun x ↦ ((M.rnDeriv Q x).toReal - 1) ^ 2) Q :=
    (hint.const_mul (lam ^ 2)).congr hsq_ae.symm
  have hchi_M_ne : InformationTheory.chiSqDiv M Q ≠ ⊤ := by
    rw [InformationTheory.chiSqDiv_of_ac hMQ]
    have hlt := ofReal_integral_eq_lintegral_ofReal hint_M (ae_of_all _ fun _ ↦ sq_nonneg _)
    rw [← hlt]; exact ENNReal.ofReal_ne_top
  have hchi_M_eq : chiSqDivReal M Q = lam ^ 2 * chiSqDivReal P Q := by
    rw [chiSqDivReal_eq_integral_of_ac hchi_M_ne, integral_congr_ae hsq_ae, integral_const_mul,
      ← chiSqDivReal_eq_integral_of_ac hchi]
  have hden_pos : 0 < lam ^ 2 * chiSqDivReal P Q := mul_pos (sq_pos_of_pos hlam0) hchi_pos
  have hdiv : lam ^ 2 * chiSqDivReal P Q / chiSqDivReal M Q = 1 := by
    rw [hchi_M_eq, div_self hden_pos.ne']
  rw [hM_eq]
  exact ⟨hdiv, by linarith⟩

end ErratumFive

/-! ### Erratum 6: Section V.A.1 Sason–Verdú Comparison Condition -/

section ErratumSix

/-- Disproof of the unsquared Sason–Verdú comparison condition in Section V.A.1: on `Bool` with
`P₀ = Ber(1/2)`, `P₁ = Ber(2/3)`, `ε = 1/3`, `m = M = 1`, and `c = 1/4`, the printed unsquared
condition holds (`klDivBase2 ≤ (φ(4/3) - φ(2/3)) * Δ * log 2 / (2 (1 + c) γ^2)`), yet the claimed
dominance `√(Δ * klDivBase2 * log 2 / (2 (1 + c) γ^2)) ≥ klDivBase2 / (φ(4/3) - φ(2/3))` fails. -/
theorem erratum_sec5a1_missing_sq_in_comparison :
    let φ (t : ℝ) : ℝ :=
      if t = 0 then 0 else if t = 1 then (Real.log 2)⁻¹ else t * (Real.log t / Real.log 2) / (t - 1)
    ∃ (P₁ P₀ : Measure Bool) (ε m M c : ℝ),
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₀ ∧
      IsInLocalQuasiEps ε m M P₁ P₀ ∧ 0 < 1 - m * ε ∧
      ε * m / (3 * (1 - m * ε) ^ 2) ≤ c ∧
      klDivBase2 P₁ P₀ ≤
        (φ (1 + M * ε) - φ (1 - m * ε)) * deltaCoeff ε P₁ P₀ * Real.log 2 /
          (2 * (1 + c) * (max m M) ^ 2) ∧
      Real.sqrt (deltaCoeff ε P₁ P₀ * klDivBase2 P₁ P₀ * Real.log 2 /
          (2 * (1 + c) * (max m M) ^ 2)) <
        klDivBase2 P₁ P₀ / (φ (1 + M * ε) - φ (1 - m * ε)) := by
  intro φ
  let p : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P₁ := bernoulliMeasure true false p; let P₀ := bernoulliMeasure true false q
  obtain ⟨hloc, hrf_raw, hrt_raw⟩ := bernoulli_local_setup (1 / 3) 1 1 (p := p) (q := q)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [p, q]) (by norm_num [p, q])
  obtain ⟨hgKL_d2, hgKL_d1⟩ := isD2Generator_klBase2
  have hrf : (P₁.rnDeriv P₀ false).toReal = 2 / 3 := by rw [hrf_raw]; norm_num [p, q]
  have hrt : (P₁.rnDeriv P₀ true).toReal = 4 / 3 := by rw [hrt_raw]; norm_num [p, q]
  have hchi_eq : chiSqDivReal P₁ P₀ = 1 / 9 := by
    rw [chiSqDivReal_eq_integral_of_ac hloc.chiSq_ne_top, integral_fintype Integrable.of_finite,
      Fintype.sum_bool, smul_eq_mul, smul_eq_mul, bernoulli_eval_false, bernoulli_eval_true,
      hrf, hrt]
    norm_num [q]
  have hdelta_eq : deltaCoeff (1 / 3) P₁ P₀ = 1 := by
    rw [deltaCoeff_eq_chiSqDivReal_div (by norm_num) hloc.chiSq_ne_top, hchi_eq]; norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_div_eq : Real.log (32 / 27 : ℝ) = 5 * Real.log 2 - 3 * Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num,
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hkl_eq : klDivBase2 P₁ P₀ = Real.log (32 / 27 : ℝ) / (3 * Real.log 2) := by
    rw [klDivBase2_eq_toReal_fDiv,
      (fDiv_fintype_eq_sum hgKL_d2 hloc.ac
        fun b ↦ by cases b <;> [rw [hrf]; rw [hrt]] <;> norm_num).2,
      Fintype.sum_bool, bernoulli_eval_false, bernoulli_eval_true, hrf, hrt, hgKL_d1,
      hlog_div_eq]
    have h1 : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 :=
      Real.log_div (by norm_num) (by norm_num)
    have h2 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
        Real.log_pow]; push_cast; ring
    rw [h1, h2]; norm_num [q]; field_simp [hlog2_pos.ne']; ring
  have hφ_diff : φ (1 + 1 * (1 / 3)) - φ (1 - 1 * (1 / 3)) = 6 * klDivBase2 P₁ P₀ := by
    have h43 : φ (1 + 1 * (1 / 3)) = 4 * (2 * Real.log 2 - Real.log 3) / Real.log 2 := by
      dsimp only [φ]
      rw [ite_eq_right_iff.mpr (by norm_num), ite_eq_right_iff.mpr (by norm_num),
        show (1 + 1 * (1 / 3 : ℝ)) = 4 / 3 by norm_num,
        Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
        Real.log_pow]
      push_cast; field_simp [hlog2_pos.ne']; ring
    have h23 : φ (1 - 1 * (1 / 3)) = -2 * (Real.log 2 - Real.log 3) / Real.log 2 := by
      dsimp only [φ]
      rw [ite_eq_right_iff.mpr (by norm_num), ite_eq_right_iff.mpr (by norm_num),
        show (1 - 1 * (1 / 3 : ℝ)) = 2 / 3 by norm_num,
        Real.log_div (by norm_num) (by norm_num)]
      field_simp [hlog2_pos.ne']; ring
    rw [h43, h23, hkl_eq, hlog_div_eq]; field_simp [hlog2_pos.ne']; ring
  have hlog32_pos : 0 < Real.log (32 / 27 : ℝ) := Real.log_pos (by norm_num)
  have hlog32_lt : Real.log (32 / 27 : ℝ) < 5 / 27 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 32 / 27) (by norm_num)]
  have hkl_pos : 0 < klDivBase2 P₁ P₀ := by rw [hkl_eq]; positivity
  refine ⟨P₁, P₀, 1 / 3, 1, 1, 1 / 4, inferInstance, inferInstance, hloc, by norm_num,
    by norm_num, ?_, ?_⟩
  · rw [hφ_diff, hdelta_eq, max_self]
    have hmul : 1 ≤ (6 * klDivBase2 P₁ P₀) * 1 * Real.log 2 / (2 * (1 + 1 / 4) * 1 ^ 2) /
        klDivBase2 P₁ P₀ := by
      have hsimp : (6 * klDivBase2 P₁ P₀) * 1 * Real.log 2 / (2 * (1 + 1 / 4) * 1 ^ 2) /
          klDivBase2 P₁ P₀ = 12 * Real.log 2 / 5 := by
        field_simp [hkl_pos.ne']; ring
      rw [hsimp]; linarith
    linarith [(le_div_iff₀ hkl_pos).mp hmul]
  · rw [hφ_diff, hdelta_eq, max_self,
      show klDivBase2 P₁ P₀ / (6 * klDivBase2 P₁ P₀) = 1 / 6 by field_simp [hkl_pos.ne']]
    have hsq_lt : 1 * klDivBase2 P₁ P₀ * Real.log 2 / (2 * (1 + 1 / 4) * 1 ^ 2) <
        (1 / 6 : ℝ) ^ 2 := by
      rw [hkl_eq, show 1 * (Real.log (32 / 27 : ℝ) / (3 * Real.log 2)) * Real.log 2 /
          (2 * (1 + 1 / 4) * 1 ^ 2) = (2 / 15 : ℝ) * Real.log (32 / 27 : ℝ) by
        field_simp [hlog2_pos.ne']; ring]
      linarith
    calc Real.sqrt (1 * klDivBase2 P₁ P₀ * Real.log 2 / (2 * (1 + 1 / 4) * 1 ^ 2))
        < Real.sqrt ((1 / 6 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq_lt
      _ = 1 / 6 := Real.sqrt_sq (by norm_num)

end ErratumSix

/-! ### Erratum 7: Section V.A.5 `χ² / KL` Lower Bound -/

section ErratumSeven

/-- Disproof of the claim in Section V.A.5 that `g₂(t) = t ^ 2 - 1` has strictly negative third
derivative `g₂'''(θ) < 0`: its third derivative is identically zero. -/
theorem erratum_sec5a5_thirdDeriv_not_neg :
    ∀ θ : ℝ, iteratedDeriv 3 (fun t : ℝ ↦ t ^ 2 - 1) θ = 0 ∧
      ¬ (iteratedDeriv 3 (fun t : ℝ ↦ t ^ 2 - 1) θ < 0) := by
  intro θ
  have hd1 : deriv (fun t : ℝ ↦ t ^ 2 - 1) = fun t : ℝ ↦ 2 * t := funext fun t ↦ by simp
  have hd2 : deriv (deriv (fun t : ℝ ↦ t ^ 2 - 1)) = fun _ : ℝ ↦ 2 := funext fun t ↦ by
    rw [hd1]; simp
  have hd3 : iteratedDeriv 3 (fun t : ℝ ↦ t ^ 2 - 1) θ = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2]; simp
  exact ⟨hd3, by linarith⟩

/-- Disproof of the `χ² / KL` lower bound in Section V.A.5 when using the printed
`c₂ = (ε m log₂ e) / (6 (1 - ε m)^2)`: on `Bool` with `P₀ = Ber(1/100)`, `P₁ = Ber(19/2000)`,
`ε = 1`, `m = 1/20`, and `M = 1/1980`, one has `IsInLocalQuasiEps` and
`c₂ < ε m / (3 (1 - m ε)^2)`, yet `χ²(P₁ ‖ P₀) / D(P₁ ‖ P₀) < 2 log 2 / (1 + c₂)`. -/
theorem erratum_sec5a5_chiSq_kl_factor :
    ∃ (P₁ P₀ : Measure Bool) (ε m M : ℝ),
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₀ ∧
      IsInLocalQuasiEps ε m M P₁ P₀ ∧ 0 < 1 - m * ε ∧
      0 < chiSqDivReal P₁ P₀ ∧
      let c₂ : ℝ := (ε * m / Real.log 2) / (6 * (1 - ε * m) ^ 2)
      c₂ < ε * m / (3 * (1 - m * ε) ^ 2) ∧
      chiSqDivReal P₁ P₀ / klDivBase2 P₁ P₀ < 2 * Real.log 2 / (1 + c₂) := by
  let q : unitInterval := ⟨1 / 100, by norm_num, by norm_num⟩
  let p : unitInterval := ⟨19 / 2000, by norm_num, by norm_num⟩
  let P₁ := bernoulliMeasure true false p; let P₀ := bernoulliMeasure true false q
  obtain ⟨hloc, hrf_raw, hrt_raw⟩ := bernoulli_local_setup 1 (1 / 20) (1 / 1980) (p := p) (q := q)
    (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
    (by norm_num [p, q]) (by norm_num [p, q])
  obtain ⟨hgKL_d2, hgKL_d1⟩ := isD2Generator_klBase2
  have hrf : (P₁.rnDeriv P₀ false).toReal = 1981 / 1980 := by rw [hrf_raw]; norm_num [p, q]
  have hrt : (P₁.rnDeriv P₀ true).toReal = 19 / 20 := by rw [hrt_raw]; norm_num [p, q]
  have hchi_eq : chiSqDivReal P₁ P₀ = 1 / 39600 := by
    rw [chiSqDivReal_eq_integral_of_ac hloc.chiSq_ne_top, integral_fintype Integrable.of_finite,
      Fintype.sum_bool, smul_eq_mul, smul_eq_mul, bernoulli_eval_false, bernoulli_eval_true,
      hrf, hrt]
    norm_num [q]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  let c₂ : ℝ := (1 * (1 / 20) / Real.log 2) / (6 * (1 - 1 * (1 / 20)) ^ 2)
  have hc₂_lt_val : c₂ < 1 / 75 := by
    dsimp only [c₂]
    have h1 : (1 * (1 / 20 : ℝ) / Real.log 2) / (6 * (1 - 1 * (1 / 20)) ^ 2) =
        10 / (1083 * Real.log 2) := by field_simp [hlog2_pos.ne']; ring
    rw [h1, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hc₂_lt : c₂ < 1 * (1 / 20) / (3 * (1 - (1 / 20) * 1) ^ 2) := by linarith
  have hc₂_nn : 0 ≤ c₂ := by dsimp only [c₂]; positivity
  -- Order-3 Taylor bounds for `f(t) = t * log t` at `19/20` and `1981/1980`
  let f : ℝ → ℝ := fun t ↦ t * Real.log t
  have hf_cd : ContDiffOn ℝ 3 f (Set.Ioi 0) :=
    contDiffOn_id.mul (ContDiffOn.log contDiffOn_id fun _ hx ↦ ne_of_gt hx)
  have hf_d1 : Set.EqOn (deriv f) (fun t ↦ Real.log t + 1) (Set.Ioi 0) :=
    fun t ht ↦ (hasDerivAt_mul_log ht.ne').deriv
  have hf_d2 : Set.EqOn (deriv (deriv f)) (fun t ↦ t⁻¹) (Set.Ioi 0) := fun t ht ↦ by
    have hev : deriv f =ᶠ[𝓝 t] fun u ↦ Real.log u + 1 :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) hf_d1
    rw [hev.deriv_eq]; exact ((hasDerivAt_log ht.ne').add_const 1).deriv
  have hf_d3 {θ : ℝ} (hθ : 0 < θ) : iteratedDeriv 3 f θ = -(θ ^ 2)⁻¹ := by
    have hev : deriv (deriv f) =ᶠ[𝓝 θ] fun u ↦ u⁻¹ :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hθ) hf_d2
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    simp [sq]
  have h19_gt : (61 / 48000 : ℝ) < (19 / 20) * Real.log (19 / 20) + 1 / 20 := by
    obtain ⟨θ, hθ, hrem⟩ := taylor_lagrange_order_three hf_cd (by simp : (1 : ℝ) ∈ interior (Ioi 0))
      (ordConnected_Ioi.uIcc_subset (by norm_num) (by norm_num)) (by norm_num : (1 : ℝ) ≠ 19 / 20)
    rw [uIoo_of_gt (by norm_num : (19 / 20 : ℝ) < 1)] at hθ
    have hθ_pos : 0 < θ := by linarith [hθ.1]
    rw [hf_d1 (by norm_num), hf_d2 (by norm_num), hf_d3 hθ_pos] at hrem
    dsimp only [f] at hrem; simp only [Real.log_one, mul_zero, zero_add] at hrem
    have hinv_gt : (1 : ℝ) < (θ ^ 2)⁻¹ :=
      (one_lt_inv₀ (sq_pos_of_pos hθ_pos)).mpr (by nlinarith [hθ.1, hθ.2])
    nlinarith
  have h1981_gt : (1 / (2 * (1980 : ℝ) ^ 2) - 1 / (6 * (1980 : ℝ) ^ 3)) <
      (1981 / 1980) * Real.log (1981 / 1980) - 1 / 1980 := by
    obtain ⟨θ, hθ, hrem⟩ := taylor_lagrange_order_three hf_cd (by simp : (1 : ℝ) ∈ interior (Ioi 0))
      (ordConnected_Ioi.uIcc_subset (by norm_num) (by norm_num))
      (by norm_num : (1 : ℝ) ≠ 1981 / 1980)
    rw [uIoo_of_lt (by norm_num : (1 : ℝ) < 1981 / 1980)] at hθ
    have hθ_pos : 0 < θ := by linarith [hθ.1]
    rw [hf_d1 (by norm_num), hf_d2 (by norm_num), hf_d3 hθ_pos] at hrem
    dsimp only [f] at hrem; simp only [Real.log_one, mul_zero, zero_add] at hrem
    have hinv_lt : (θ ^ 2)⁻¹ < 1 :=
      (inv_lt_one₀ (sq_pos_of_pos hθ_pos)).mpr (by nlinarith [hθ.1])
    nlinarith
  have hkl_nats : (klDivBase2 P₁ P₀) * Real.log 2 =
      (99 / 100 : ℝ) * ((1981 / 1980) * Real.log (1981 / 1980) - 1 / 1980) +
        (1 / 100 : ℝ) * ((19 / 20) * Real.log (19 / 20) + 1 / 20) := by
    rw [klDivBase2_eq_toReal_fDiv,
      (fDiv_fintype_eq_sum hgKL_d2 hloc.ac
        fun b ↦ by cases b <;> [rw [hrf]; rw [hrt]] <;> norm_num).2,
      Fintype.sum_bool, bernoulli_eval_false, bernoulli_eval_true, hrf, hrt, hgKL_d1]
    norm_num [q]; field_simp [hlog2_pos.ne']; ring
  have hkl_pos : 0 < klDivBase2 P₁ P₀ := by
    have hprod_pos : 0 < klDivBase2 P₁ P₀ * Real.log 2 := by rw [hkl_nats]; linarith
    exact pos_of_mul_pos_left hprod_pos hlog2_pos.le
  refine ⟨P₁, P₀, 1, 1 / 20, 1 / 1980, inferInstance, inferInstance, hloc, by norm_num,
    by rw [hchi_eq]; norm_num, hc₂_lt, ?_⟩
  change chiSqDivReal P₁ P₀ / klDivBase2 P₁ P₀ < 2 * Real.log 2 / (1 + c₂)
  rw [div_lt_div_iff₀ hkl_pos (by linarith)]
  nlinarith [hchi_eq, hkl_nats, h19_gt, h1981_gt, hc₂_lt_val]

end ErratumSeven

/-! ### Erratum 8: Section V.A.6 Hellinger Divergence of Order `α` vs KL -/

section ErratumEight

/-- Disproof of the formula `γ_inf(g_{H,α}) = M α (α - 2) / (1 + M ε)^{3 - α}` in Section V.A.6
for `0 < α < 2`, `α ≠ 1`: the true `gammaInf` is strictly smaller
(`M α (α - 2) / (1 - m ε)^{3 - α}`). -/
theorem erratum_sec5a6_gammaInf_gt {α ε m M : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) (hmε : 0 < 1 - m * ε) :
    let g : ℝ → ℝ := fun t ↦ (t ^ α - 1) / (α - 1)
    gammaInf g ε m M < M * (α * (α - 2) / (1 + M * ε) ^ (3 - α)) := by
  intro g
  have hα_sub : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have hcd : ContDiffOn ℝ 3 g (Set.Ioi 0) :=
    ((contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt hx).sub contDiffOn_const).div_const _
  have hd1 : Set.EqOn (deriv g) (fun t ↦ (α / (α - 1)) * t ^ (α - 1)) (Set.Ioi 0) := fun t ht ↦ by
    have h := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).sub_const 1).div_const (α - 1)
    rw [h.deriv]; field_simp [hα_sub]
  have hd2 : Set.EqOn (deriv (deriv g)) (fun t ↦ α * t ^ (α - 2)) (Set.Ioi 0) := fun t ht ↦ by
    have hev : deriv g =ᶠ[𝓝 t] fun u ↦ (α / (α - 1)) * u ^ (α - 1) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) hd1
    have h := ((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl ht.ne')).const_mul
      (α / (α - 1))).deriv
    rw [hev.deriv_eq, h, show α - 1 - 1 = α - 2 by ring]; field_simp [hα_sub]
  have hd3 {θ : ℝ} (hθ : 0 < θ) : iteratedDeriv 3 g θ = α * (α - 2) / θ ^ (3 - α) := by
    have hev : deriv (deriv g) =ᶠ[𝓝 θ] fun u ↦ α * u ^ (α - 2) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hθ) hd2
    have h := ((Real.hasDerivAt_rpow_const (p := α - 2) (Or.inl hθ.ne')).const_mul α).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, h,
      show α - 2 - 1 = -(3 - α) by ring, Real.rpow_neg hθ.le, div_eq_mul_inv]
    ring
  have hneg : ∀ θ ∈ Set.Ioo (1 - m * ε) (1 + M * ε), iteratedDeriv 3 g θ ≤ 0 := fun θ hθ ↦ by
    have hθ0 : 0 < θ := hmε.trans hθ.1
    rw [hd3 hθ0]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hα0.le (by linarith))
      (Real.rpow_nonneg hθ0.le _)
  have hformula := (gammaSup_gammaInf_of_thirdDeriv_nonpos hcd hε hm hM hmε hneg).2
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (1 - m * ε) (1 + M * ε) := ⟨by nlinarith, by nlinarith⟩
  have hbdd : BddBelow (iteratedDeriv 3 g '' Set.Ioo (1 - m * ε) (1 + M * ε)) :=
    ⟨α * (α - 2) / (1 - m * ε) ^ (3 - α), by
      rintro _ ⟨θ, hθ, rfl⟩
      have hθ0 : 0 < θ := hmε.trans hθ.1
      rw [hd3 hθ0, div_eq_mul_inv, div_eq_mul_inv]
      refine mul_le_mul_of_nonpos_left (inv_anti₀ (Real.rpow_pos_of_pos hmε _) ?_)
        (mul_nonpos_of_nonneg_of_nonpos hα0.le (by linarith))
      exact Real.rpow_le_rpow hmε.le hθ.1.le (by linarith)⟩
  have hinf_le : sInf (iteratedDeriv 3 g '' Set.Ioo (1 - m * ε) (1 + M * ε)) ≤ α * (α - 2) := by
    have h1 := csInf_le hbdd ⟨1, h1_mem, rfl⟩
    rw [hd3 zero_lt_one, Real.one_rpow, div_one] at h1
    exact h1
  have hpow_gt : 1 < (1 + M * ε) ^ (3 - α) := Real.one_lt_rpow (by nlinarith) (by linarith)
  have hnum_neg : α * (α - 2) < 0 := mul_neg_of_pos_of_neg hα0 (by linarith)
  have hstrict : α * (α - 2) < α * (α - 2) / (1 + M * ε) ^ (3 - α) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  rw [hformula]
  exact mul_lt_mul_of_pos_left (hinf_le.trans_lt hstrict) hM

/-- Disproof of the `H_α / KL` lower bound in Section V.A.6 when using the printed `cBar₁`: on
`Bool` with `α = 1/2`, `P₀ = Ber(300/319)`, `P₁ = Ber(243/319)`, `ε = 1`, `m = 19/100`, and `M = 3`,
one has `IsInLocalQuasiEps`, yet
`H_α(P₁, P₀) / klDivBase2 P₁ P₀ < α log 2 (1 + cBar₁) / (1 + c₂)`. -/
theorem erratum_sec5a6_hellinger_kl_counterexample :
    ∃ (P₁ P₀ : Measure Bool) (α ε m M : ℝ),
      0 < α ∧ α < 2 ∧ α ≠ 1 ∧
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₀ ∧
      IsInLocalQuasiEps ε m M P₁ P₀ ∧ 0 < 1 - m * ε ∧ 0 < chiSqDivReal P₁ P₀ ∧
      let cBar₁ : ℝ := ε * M * (α - 2) / (3 * (1 + ε * M) ^ (3 - α))
      let c₂ : ℝ := ε * m / (3 * (1 - ε * m) ^ 2)
      hellingerOrderDiv α P₁ P₀ / klDivBase2 P₁ P₀ <
        α * Real.log 2 * (1 + cBar₁) / (1 + c₂) := by
  let q : unitInterval := ⟨300 / 319, by norm_num, by norm_num⟩
  let p : unitInterval := ⟨243 / 319, by norm_num, by norm_num⟩
  let P₁ := bernoulliMeasure true false p; let P₀ := bernoulliMeasure true false q
  obtain ⟨hloc, hrf_raw, hrt_raw⟩ := bernoulli_local_setup 1 (19 / 100) 3 (p := p) (q := q)
    (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
    (by norm_num [p, q]) (by norm_num [p, q])
  obtain ⟨hgKL_d2, hgKL_d1⟩ := isD2Generator_klBase2
  have hrf : (P₁.rnDeriv P₀ false).toReal = 4 := by rw [hrf_raw]; norm_num [p, q]
  have hrt : (P₁.rnDeriv P₀ true).toReal = 81 / 100 := by rw [hrt_raw]; norm_num [p, q]
  have hchi_eq : chiSqDivReal P₁ P₀ = 57 / 100 := by
    rw [chiSqDivReal_eq_integral_of_ac hloc.chiSq_ne_top, integral_fintype Integrable.of_finite,
      Fintype.sum_bool, smul_eq_mul, smul_eq_mul, bernoulli_eval_false, bernoulli_eval_true,
      hrf, hrt]
    norm_num [q]
  have hhell_fin : InformationTheory.hellingerIntegral (1 / 2) P₁ P₀ ≠ ⊤ :=
    ne_of_lt ((InformationTheory.hellingerIntegral_le_one (by norm_num)).trans_lt
      ENNReal.one_lt_top)
  let gH : ℝ → ℝ := fun t ↦ (t ^ (1 / 2 : ℝ) - 1) / (1 / 2 - 1)
  have hgH_eq : ∀ t ≥ 0, gH t = -2 * (Real.sqrt t - 1) := fun t _ ↦ by
    dsimp only [gH]; rw [← Real.sqrt_eq_rpow]; ring
  have hgH_d2 : IsD2Generator gH := by
    have hcvx : ConvexOn ℝ (Set.Ioi 0) gH := by
      have hc := ((Real.concaveOn_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)).subset (Ioi_subset_Ici le_rfl)
        (convex_Ioi 0)).neg.add_const 1
      exact (hc.smul (by norm_num : (0 : ℝ) ≤ 2)).congr fun t _ ↦ by
        simp only [Pi.add_apply, Pi.neg_apply, smul_eq_mul, gH]; ring
    have hcd : ContDiffOn ℝ 3 gH (Set.Ioi 0) :=
      ((contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt hx).sub contDiffOn_const).div_const _
    exact ⟨hcvx, by simp [gH], hcd⟩
  have hgH_d1 : deriv gH 1 = -1 := by
    have h := ((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl one_ne_zero)).sub_const
      1).div_const (1 / 2 - 1)
    rw [h.deriv]; norm_num
  have hhell_eq : hellingerOrderDiv (1 / 2) P₁ P₀ = 22 / 319 := by
    rw [hellingerOrderDiv_eq_toReal_fDiv (by norm_num) (by norm_num) hloc.ac hhell_fin,
      (fDiv_fintype_eq_sum hgH_d2 hloc.ac
        fun b ↦ by cases b <;> [rw [hrf]; rw [hrt]] <;> norm_num).2,
      Fintype.sum_bool, bernoulli_eval_false, bernoulli_eval_true, hrf, hrt, hgH_d1,
      hgH_eq _ (by norm_num), hgH_eq _ (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      show Real.sqrt (81 / 100 : ℝ) = 9 / 10 by
        rw [show (81 / 100 : ℝ) = (9 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    norm_num [q]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hkl_nats : klDivBase2 P₁ P₀ * Real.log 2 =
      (19 / 319 : ℝ) * (4 * Real.log 4 - 3) +
        (300 / 319 : ℝ) * ((81 / 100) * Real.log (81 / 100) + 19 / 100) := by
    rw [klDivBase2_eq_toReal_fDiv,
      (fDiv_fintype_eq_sum hgKL_d2 hloc.ac
        fun b ↦ by cases b <;> [rw [hrf]; rw [hrt]] <;> norm_num).2,
      Fintype.sum_bool, bernoulli_eval_false, bernoulli_eval_true, hrf, hrt, hgKL_d1]
    norm_num [q]; field_simp [hlog2_pos.ne']; ring
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have hlog81_ge : -(2 / 9 : ℝ) ≤ Real.log (81 / 100) := by
    have hpow : Real.log (81 / 100 : ℝ) = 2 * Real.log (9 / 10) := by
      rw [show (81 / 100 : ℝ) = (9 / 10 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    have hinv : Real.log (9 / 10 : ℝ) = -Real.log (10 / 9) := by
      rw [show (9 / 10 : ℝ) = (10 / 9 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have hle := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
    linarith
  have hkl_prod_gt : (51 / 319 : ℝ) < klDivBase2 P₁ P₀ * Real.log 2 := by
    rw [hkl_nats, hlog4_eq]; nlinarith
  have hkl_pos : 0 < klDivBase2 P₁ P₀ := pos_of_mul_pos_left (by linarith) hlog2_pos.le
  have h4_rpow : (1 + (1 : ℝ) * 3) ^ (3 - (1 / 2 : ℝ)) = 32 := by
    have h1 : (1 + (1 : ℝ) * 3) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h1, ← Real.rpow_mul zero_le_two, show (2 : ℝ) * (3 - 1 / 2) = (5 : ℕ) by norm_num,
      Real.rpow_natCast]
    norm_num
  refine ⟨P₁, P₀, 1 / 2, 1, 19 / 100, 3, by norm_num, by norm_num, by norm_num,
    inferInstance, inferInstance, hloc, by norm_num, by rw [hchi_eq]; norm_num, ?_⟩
  dsimp only
  rw [h4_rpow, hhell_eq, div_lt_div_iff₀ hkl_pos (by norm_num)]
  nlinarith

end ErratumEight

/-! ### Erratum 9: Section V.B Discrete Alphabet Equivalence at `c = 1` -/

section ErratumNine

/-- Disproof of the Section V.B sample-size condition with `c = 1` when `k < m`: for all
`2 < n` and `0 < k < m`, `2 k^2 > (1 + 1) m^2 + 2 (1 + 1) / n` is impossible, and the printed
`c = 1` rate bound `log₂(1 + 2 / (m^2 n)) ≥ (1 + 1) / (n k^2 log 2)` fails. -/
theorem erratum_sec5b_c_one_vacuous {n m k : ℕ} (hn : 2 < n) (hk : 0 < k) (hkm : k < m) :
    ¬ (2 * (k : ℝ) ^ 2 > (1 + 1) * (m : ℝ) ^ 2 + 2 * (1 + 1) / (n : ℝ)) ∧
      Real.logb 2 (1 + 2 / ((m : ℝ) ^ 2 * n)) <
        (1 + 1) / ((n : ℝ) * (k : ℝ) ^ 2 * Real.log 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk_lt_m : (k : ℝ) < (m : ℝ) := by exact_mod_cast hkm
  have hk_sq_lt : (k : ℝ) ^ 2 < (m : ℝ) ^ 2 := by nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨fun hgt ↦ by linarith [show (0 : ℝ) < 2 * (1 + 1) / (n : ℝ) by positivity], ?_⟩
  rw [Real.logb]
  have hlog_le : Real.log (1 + 2 / ((m : ℝ) ^ 2 * n)) ≤ 2 / ((m : ℝ) ^ 2 * n) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 2 / ((m : ℝ) ^ 2 * n))]
  have hfrac_lt : 2 / ((m : ℝ) ^ 2 * n) < 2 / ((n : ℝ) * (k : ℝ) ^ 2) :=
    div_lt_div_of_pos_left zero_lt_two (by positivity) (by nlinarith)
  rw [show (1 + 1) / ((n : ℝ) * (k : ℝ) ^ 2 * Real.log 2) =
    (2 / ((n : ℝ) * (k : ℝ) ^ 2)) / Real.log 2 by ring]
  exact div_lt_div_of_pos_right (hlog_le.trans_lt hfrac_lt) hlog2_pos

end ErratumNine

/-! ### Erratum 10: Section VI Growing-Cells `f`-Divergence Counterexample -/

section ErratumTen

private lemma sum_sq_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    (∑ i : ι, u i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, u i ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ i : ι, ∑ j : ι, (u i - u j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i : ι, ∑ j : ι, (u i - u j) ^ 2 =
      2 * ((Fintype.card ι : ℝ) * ∑ i : ι, u i ^ 2 - (∑ i : ι, u i) ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- Disproof of the growing-cells `f`-divergence asymptotic normality claim under
`min_i n p_i → ∞` alone: for `g(t) = (t - 1)^2 + (t - 1)^4`, `ι r = Fin ((r + 2)^4)`,
`n r = (r + 2)^5`, and uniform `p r`, one has `Fintype.card (ι r) → ∞` and
`min_i n_r p_{r,i} = r + 2 → ∞`, yet the normalized `f`-divergence statistic fails to converge in
distribution to `gaussianReal 0 1` (since `k_r^2 / min_i (n_r p_{r,i}) = (r + 2)^3 → ∞`). -/
theorem erratum_sec6_cor5_min_np_insufficient :
    let g : ℝ → ℝ := fun t ↦ (t - 1) ^ 2 + (t - 1) ^ 4
    let ι : ℕ → Type := fun r ↦ Fin ((r + 2) ^ 4)
    let n : ℕ → ℕ := fun r ↦ (r + 2) ^ 5
    let p : ∀ r, StdSimplex ℝ≥0 (ι r) := fun r ↦
      { weights := Finsupp.equivFunOnFinite.symm fun _ : ι r ↦ (((r + 2) ^ 4 : ℕ) : ℝ≥0)⁻¹
        nonneg := fun _ ↦ by positivity
        total := by
          dsimp only [ι]; rw [Finsupp.sum_fintype _ _ (by simp)]
          simp }
    IsD2Generator g ∧ 0 < iteratedDeriv 2 g 1 ∧ Tendsto g (𝓝[>] 0) (𝓝 (g 0)) ∧
      Tendsto (fun r ↦ Fintype.card (ι r)) atTop atTop ∧
      (∀ C : ℝ, ∀ᶠ r in atTop, ∀ i : ι r, C ≤ (n r : ℝ) * (p r).weights i) ∧
      let _ := fun r ↦ isProbabilityMeasure_multinomialMeasure (n r) (p r)
      ¬ TendstoInDistribution
        (fun r (N : ι r → ℕ) ↦
          ((2 * (n r : ℝ) / iteratedDeriv 2 g 1) *
              (InformationTheory.fDiv g (empiricalCategoricalMeasure (n r) N)
                (categoricalMeasure (p r))).toReal -
              ((Fintype.card (ι r) : ℝ) - 1)) /
            Real.sqrt (2 * ((Fintype.card (ι r) : ℝ) - 1)))
        atTop (id : ℝ → ℝ) (fun r ↦ multinomialMeasure (n r) (p r)) (gaussianReal 0 1) := by
  intro g ι n p
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g := by
    refine ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h2 := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
      (mem_univ (x - 1)) (mem_univ (y - 1)) ha hb hab
    have h4 := (Even.convexOn_pow ⟨2, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 4)).2
      (mem_univ (x - 1)) (mem_univ (y - 1)) ha hb hab
    have hlin : a * (x - 1) + b * (y - 1) = a * x + b * y - 1 := by linear_combination -1 * hab
    simp only [smul_eq_mul, hlin] at h2 h4 ⊢; dsimp only [g]; linarith
  have hg_d2 : IsD2Generator g :=
    ⟨hg_cvx, by norm_num [g], (by fun_prop : ContDiff ℝ 3 g).contDiffOn⟩
  have hd1 : deriv g = fun t : ℝ ↦ 2 * (t - 1) + 4 * (t - 1) ^ 3 := funext fun t ↦ by
    have h1 := ((hasDerivAt_id t).sub_const 1).pow 2
    have h2 := ((hasDerivAt_id t).sub_const 1).pow 4
    simpa [g] using (h1.fun_add h2).deriv |>.trans (by norm_num)
  have hd2_fn : deriv (deriv g) = fun t : ℝ ↦ 2 + 12 * (t - 1) ^ 2 := funext fun t ↦ by
    rw [hd1]
    have h1 := ((hasDerivAt_id t).sub_const 1).const_mul (2 : ℝ)
    have h2 := (((hasDerivAt_id t).sub_const 1).pow 3).const_mul (4 : ℝ)
    simpa using (h1.fun_add h2).deriv |>.trans (by norm_num; ring)
  have hg2 : iteratedDeriv 2 g 1 = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2_fn]; norm_num
  have hg0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
    ((by fun_prop : Continuous g).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hcard : Tendsto (fun r ↦ Fintype.card (ι r)) atTop atTop := by
    simp only [ι, Fintype.card_fin]
    refine tendsto_atTop_mono (fun r ↦ ?_) tendsto_id
    have h1 : r ≤ r + 2 := Nat.le_add_right r 2
    have h2 : r + 2 ≤ (r + 2) ^ 4 := Nat.le_self_pow (by omega) _
    exact h1.trans h2
  have hnp_val (r : ℕ) (i : ι r) : (n r : ℝ) * (p r).weights i = (r : ℝ) + 2 := by
    dsimp only [n, p, ι]; rw [Finsupp.coe_equivFunOnFinite_symm]; push_cast
    field_simp [(by positivity : (0 : ℝ) < (r : ℝ) + 2).ne']
  have hnp : ∀ C : ℝ, ∀ᶠ r in atTop, ∀ i : ι r, C ≤ (n r : ℝ) * (p r).weights i := fun C ↦ by
    filter_upwards [eventually_ge_atTop (Nat.ceil C)] with r hr i
    rw [hnp_val]; linarith [(Nat.le_ceil C).trans (Nat.cast_le.mpr hr)]
  refine ⟨hg_d2, by rw [hg2]; norm_num, hg0, hcard, hnp, fun hY ↦ ?_⟩
  let _ := fun r ↦ isProbabilityMeasure_multinomialMeasure (n r) (p r)
  let Y : ∀ r, (ι r → ℕ) → ℝ := fun r N ↦
    ((2 * (n r : ℝ) / iteratedDeriv 2 g 1) *
        (InformationTheory.fDiv g (empiricalCategoricalMeasure (n r) N)
          (categoricalMeasure (p r))).toReal -
        ((Fintype.card (ι r) : ℝ) - 1)) /
      Real.sqrt (2 * ((Fintype.card (ι r) : ℝ) - 1))
  let Z : ∀ r, (ι r → ℕ) → ℝ := fun r N ↦
    tumanyanNormalizedChiSq (n r) N (fun i ↦ ((p r).weights i : ℝ))
  have hZ : TendstoInDistribution Z atTop (id : ℝ → ℝ)
      (fun r ↦ multinomialMeasure (n r) (p r)) (gaussianReal 0 1) :=
    tendstoInDistribution_tumanyanNormalizedChiSq_multinomialMeasure n p HasLaw.id hcard hnp
  -- For `r ≥ 4` and `∑ i, N i = n r`, `Y r N ≤ 0 → Z r N ≤ -1 / 2`
  have hsub_ae : ∀ r ≥ 4, ∀ᵐ N ∂multinomialMeasure (n r) (p r), Y r N ≤ 0 → Z r N ≤ -1 / 2 := by
    classical
    intro r hr
    have hm_ge : (6 : ℝ) ≤ (r : ℝ) + 2 := by exact_mod_cast (by omega : 6 ≤ r + 2)
    set m : ℝ := (r : ℝ) + 2
    have hm_pos : 0 < m := by linarith
    have hk_eq : (Fintype.card (ι r) : ℝ) = m ^ 4 := by
      simp only [ι, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, m]
    have hm2_ge : (36 : ℝ) ≤ m ^ 2 := by nlinarith
    have hm4_ge : (36 : ℝ) * m ^ 2 ≤ m ^ 4 := by nlinarith
    have hk1_pos : 0 < (Fintype.card (ι r) : ℝ) - 1 := by rw [hk_eq]; linarith
    have hden_pos : 0 < Real.sqrt (2 * ((Fintype.card (ι r) : ℝ) - 1)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hden_lt : Real.sqrt (2 * ((Fintype.card (ι r) : ℝ) - 1)) < 2 * m ^ 2 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * m ^ 2)]
      exact Real.sqrt_lt_sqrt (by positivity) (by rw [hk_eq]; nlinarith)
    have hp_pos : ∀ i : ι r, 0 < (p r).weights i := fun i ↦ by
      dsimp only [p, ι]; rw [Finsupp.coe_equivFunOnFinite_symm]; positivity
    have hn_ne : n r ≠ 0 := by dsimp only [n]; positivity
    have hae_sum : ∀ᵐ N ∂multinomialMeasure (n r) (p r), ∑ i, N i = n r := by
      rw [ae_iff]
      have hs : MeasurableSet {N : ι r → ℕ | ∑ i, N i = n r} :=
        measurableSet_eq_fun (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
          measurable_const
      rw [show {N : ι r → ℕ | ¬ ∑ i, N i = n r} = {N : ι r → ℕ | ∑ i, N i = n r}ᶜ from rfl,
        prob_compl_eq_zero_iff hs, multinomialMeasure_sum_eq]
    filter_upwards [hae_sum] with N hN hY_le
    let _ : IsProbabilityMeasure (empiricalCategoricalMeasure (n r) N) :=
      isProbabilityMeasure_empiricalCategoricalMeasure hn_ne hN
    have hp_sing (i : ι r) : categoricalMeasure (p r) {i} ≠ 0 := by
      rw [categoricalMeasure_singleton]; exact ENNReal.coe_ne_zero.mpr (hp_pos i).ne'
    have hPQ : empiricalCategoricalMeasure (n r) N ≪ categoricalMeasure (p r) :=
      TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hp_sing
    have hfin := fDiv_empiricalCategoricalMeasure_ne_top hg_d2 hg0 hn_ne hN hp_pos
    have hrn (i : ι r) :
        ((empiricalCategoricalMeasure (n r) N).rnDeriv (categoricalMeasure (p r)) i).toReal =
          (N i : ℝ) / m := by
      rw [Measure.rnDeriv_eq_measure_singleton_div (hp_sing i)
        (by rw [categoricalMeasure_singleton]; exact ENNReal.coe_ne_top), ENNReal.toReal_div,
        empiricalCategoricalMeasure_singleton, categoricalMeasure_singleton, ENNReal.coe_toReal,
        ENNReal.toReal_ofReal (by positivity), div_div, hnp_val]
    have hfdiv_sum : (2 * (n r : ℝ) / iteratedDeriv 2 g 1) *
        (InformationTheory.fDiv g (empiricalCategoricalMeasure (n r) N)
          (categoricalMeasure (p r))).toReal =
        ∑ i : ι r, (((N i : ℝ) - m) ^ 2 / m + ((N i : ℝ) - m) ^ 4 / m ^ 3) := by
      rw [fDiv_toReal_eq_integral_sub_deriv hg_d2 hfin hPQ (Or.inl hg0),
        integral_fintype Integrable.of_finite, hg2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_eq_mul, categoricalMeasure_real_singleton, hrn i, hd1]
      have hp_eq : ((p r).weights i : ℝ) = m⁻¹ ^ 4 := by
        dsimp only [p, ι]; rw [Finsupp.coe_equivFunOnFinite_symm]; push_cast; simp [m, inv_pow]
      have hn_eq : (n r : ℝ) = m ^ 5 := by dsimp only [n]; push_cast; rfl
      rw [hp_eq, hn_eq]; dsimp only [g]; norm_num; field_simp [hm_pos.ne']
    let u : ι r → ℝ := fun i ↦ ((N i : ℝ) - m) ^ 2 / m
    have hT_eq :
        pearsonChiSquaredStat (n r) N (fun i ↦ ((p r).weights i : ℝ)) = ∑ i : ι r, u i := by
      rw [pearsonChiSquaredStat_def]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hnp_val]
    have hY_decomp : Y r N =
        Z r N + (∑ i : ι r, u i ^ 2) / (m * Real.sqrt (2 * ((Fintype.card (ι r) : ℝ) - 1))) := by
      dsimp only [Y, Z]; rw [hfdiv_sum, Finset.sum_add_distrib, ← hT_eq,
        tumanyanNormalizedChiSq_def, add_sub_right_comm, add_div]
      congr 1; rw [Finset.sum_div, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [u]; field_simp [hm_pos.ne']
    by_contra hZ_gt; push Not at hZ_gt
    have hT_gt : (1 / 2 : ℝ) * m ^ 4 < ∑ i : ι r, u i := by
      rw [← hT_eq]; dsimp only [Z] at hZ_gt; rw [tumanyanNormalizedChiSq_def] at hZ_gt
      have h1 := (lt_div_iff₀ hden_pos).mp hZ_gt
      rw [hk_eq, ← pearsonChiSquaredStat_def] at h1
      rw [hk_eq] at hden_lt
      nlinarith
    have hcs : ((1 / 2 : ℝ) * m ^ 4) ^ 2 ≤ m ^ 4 * ∑ i : ι r, u i ^ 2 :=
      (pow_le_pow_left₀ (by positivity) hT_gt.le 2).trans
        (hk_eq ▸ sum_sq_le_card_mul_sum_sq u)
    have hsum_u2 : (1 / 4 : ℝ) * m ^ 4 ≤ ∑ i : ι r, u i ^ 2 := by nlinarith [pow_pos hm_pos 4]
    have hquart_gt : (1 / 2 : ℝ) <
        (∑ i : ι r, u i ^ 2) / (m * Real.sqrt (2 * ((Fintype.card (ι r) : ℝ) - 1))) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith [hY_decomp]
  have hcdf_le : ∀ r ≥ 4,
      cdf ((multinomialMeasure (n r) (p r)).map (Y r)) 0 ≤
        cdf ((multinomialMeasure (n r) (p r)).map (Z r)) (-1 / 2) := by
    intro r hr
    rw [Measure.cdf_map _ _ (measurable_of_countable _).aemeasurable,
      Measure.cdf_map _ _ (measurable_of_countable _).aemeasurable,
      measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (hsub_ae r hr))
  have hlimY := hY.tendsto_cdf_of_continuousAt
    (by rw [Measure.map_id]; exact (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0
      one_ne_zero 0).continuousAt)
  have hlimZ := hZ.tendsto_cdf_of_continuousAt
    (by rw [Measure.map_id]; exact (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0
      one_ne_zero (-1 / 2)).continuousAt)
  rw [Measure.map_id] at hlimY hlimZ
  have hlim_le : cdf (gaussianReal 0 1) 0 ≤ cdf (gaussianReal 0 1) (-1 / 2) :=
    le_of_tendsto_of_tendsto hlimY hlimZ (eventually_ge_atTop 4 |>.mono hcdf_le)
  exact (TauCeti.Probability.strictMono_cdf_gaussianReal (m := 0) one_ne_zero
    (by norm_num : (-1 / 2 : ℝ) < 0)).not_ge hlim_le

end ErratumTen

end Papers.arxiv_2406_00939
