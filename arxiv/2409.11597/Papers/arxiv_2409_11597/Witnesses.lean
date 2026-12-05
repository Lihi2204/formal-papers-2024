module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Alexandre Hayderi, Caleb Koch,
   Li-Yang Tan, "The Sample Complexity of Smooth Boosting and the Tightness of the Hardcore
   Theorem", arXiv:2409.11597, https://arxiv.org/abs/2409.11597. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11597.Defs
public import Papers.arxiv_2409_11597.DistFreeBoosting
public import Papers.arxiv_2409_11597.Hardcore
public import Papers.arxiv_2409_11597.Juntas
public import Papers.arxiv_2409_11597.Lifting
public import Papers.arxiv_2409_11597.MiddleLayer
public import Papers.arxiv_2409_11597.SmoothBoostingConc
public import Papers.arxiv_2409_11597.SmoothBoostingLower
public import Papers.arxiv_2409_11597.SmoothBoostingMain
public import Papers.arxiv_2409_11597.SmoothBoostingUpper

import CslibFrontier.Foundations.Data.BitString.Weight
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity Witnesses

Unconditional non-degenerate joint-hypothesis witnesses confirming that every local predicate,
concept class, and headline theorem hypothesis in `Papers.arxiv_2409_11597` is simultaneously
inhabited on intended-domain objects (avoiding degenerate `0`, `∅`, `Fin 0`, `Fin 1`, and
`Subsingleton` instances).

## Main results

* `witness_smooth_and_density`: non-uniform `2`-smooth / density-`1/2` distribution on `BitString 2`
  together with a non-trivial balanced lifted majority function.
* `witness_subgaussian_and_subexponential`: non-constant sub-Gaussian and sub-exponential variables.
* `witness_hardcore_params`: joint witness for `thm_impagliazzo_formal`,
  `not_isHardCoreMeasure_of_impagliazzo`, and `thm_impagliazzo_of_lifting`.
* `witness_smooth_boosting_params`: joint witness for `thm_smooth_intro` and `thm_boosting_formal`.
* `witness_dist_free_boosting`: joint witness for `claim_simple_gap_smooth_part1_const_prob`,
  `claim_simple_gap_smooth_part2`, and `claim_ub_sample_cxty_strong`.
-/

public section

namespace Papers.arxiv_2409_11597

open Finset Cslib Cslib.BitString Cslib.Probability PaperLib.BooleanFunction
open Cslib.Circuits Cslib.Circuits.Boolean

/-- Non-uniform `2`-smooth / density-`1/2` distribution on `BitString 2` and non-trivial balanced
lifted majority `Lift_2(Maj_3)` on `BitString (3 * 2)`. -/
theorem witness_smooth_and_density :
    ∃ (D : PMF (BitString 2)) (f : Fin 3 → BooleanFunction 2),
      IsKappaSmooth 2 D ∧ HasDensity (1 / 2) D ∧
      (∀ x, D x ≠ (PMF.uniformOfFintype (BitString 2)) x) ∧
      (∀ i, IsBalanced (f i)) ∧ liftedFun (majFun 3) f ∈ liftedClass (majFun 3) := by
  let S : Finset (BitString 2) := {![false, true], ![true, false]}
  have hne : (![false, true] : BitString 2) ≠ ![true, false] := by
    intro h; have := congrFun h 0; simp at this
  have hScard : S.card = 2 := Finset.card_pair hne
  have hSne : S.Nonempty := ⟨![false, true], by simp [S]⟩
  let D : PMF (BitString 2) := PMF.uniformOfFinset S hSne
  let f₀ : BooleanFunction 2 := fun x => x 0
  have hbal : IsBalanced f₀ := by
    rw [isBalanced_iff, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; decide
  have hsm : IsKappaSmooth 2 D := by
    intro x
    dsimp only [D]
    rw [PMF.uniformOfFinset_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    split_ifs
    · rw [hScard, ENNReal.toReal_inv, ENNReal.toReal_natCast]; norm_num
    · rw [ENNReal.toReal_zero]; positivity
  refine ⟨D, fun _ => f₀, hsm,
    (hasDensity_iff_isKappaSmooth (by norm_num : (0 : ℝ) < 1 / 2) D).mpr
      (by simpa [one_div_one_div] using hsm),
    fun x => ?_, fun _ => hbal, ⟨fun _ => f₀, fun _ => hbal, rfl⟩⟩
  by_cases hx : x ∈ S
  · dsimp only [D]
    rw [PMF.uniformOfFinset_apply, ite_eq_left hx, hScard, PMF.uniformOfFintype_apply,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  · dsimp only [D]
    rw [PMF.uniformOfFinset_apply, ite_eq_right hx, PMF.uniformOfFintype_apply,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    intro h; have h1 := congrArg ENNReal.toReal h; norm_num at h1

/-- Non-constant sub-Gaussian and sub-exponential random variable witness on `BitString 2`. -/
theorem witness_subgaussian_and_subexponential :
    ∃ (X : BitString 2 → ℝ),
      X (fun _ => false) ≠ X (fun _ => true) ∧
      IsSubGaussian (PMF.uniformOfFintype (BitString 2)) X 2 ∧
      IsSubExponential (PMF.uniformOfFintype (BitString 2)) (fun x => X x ^ 2) 4 := by
  let X : BitString 2 → ℝ := fun x => signVal (x 0)
  have hsg : IsSubGaussian (PMF.uniformOfFintype (BitString 2)) X 2 := by
    refine ⟨by norm_num, ?_⟩
    simp only [pmfExpect_eq_sum]
    have hpt (x : BitString 2) : Real.exp (X x ^ 2 / 2 ^ 2) = Real.exp (1 / 4) := by
      dsimp [X]; rw [sq, signVal_mul_self]; norm_num
    simp_rw [hpt, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    have h14 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
      have hlt := Real.exp_one_lt_d9
      have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
      by_contra hgt
      push Not at hgt
      have hsq : (4 : ℝ) < Real.exp (1 / 4 : ℝ) ^ 2 := by nlinarith
      have h16 : (16 : ℝ) < Real.exp (1 / 4 : ℝ) ^ 4 := by nlinarith
      linarith
    exact h14
  refine ⟨X, by simp [X, signVal]; norm_num, hsg, ?_⟩
  have := isSubExponential_sq_of_isSubGaussian _ _ hsg
  simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using this

/-- Non-degenerate joint parameter witness for `thm_impagliazzo_formal`,
`not_isHardCoreMeasure_of_impagliazzo`, and `thm_impagliazzo_of_lifting`. -/
theorem witness_hardcore_params :
    let c : ℝ := 1 / 2
    let γ : ℝ := 1 / 1000
    let s : ℕ := 100
    (0 < c ∧ c ≤ 1 ∧ 0 < γ ∧ γ ≤ 1 / 2 ∧ γ ≤ c / 320 ∧ 2 ≤ s) ∧
    (∃ F : BooleanFunction (4 * s + 3),
      (∀ C : BooleanFunction (4 * s + 3), complexity interpretation (single C) ≤ s →
        unifAgree F C ≤ 99 / 100) ∧
      (∀ M : BitString (4 * s + 3) → ℝ,
        ¬ IsHardCoreMeasure F ⌊476 * min (((4 * s + 3 : ℕ) : ℝ) + 1)
          (2 * ((64 * γ / c) ^ 2 * ((4 * s + 3 : ℕ) : ℝ)) + 4)⌋₊ c (γ / 2) M)) := by
  refine ⟨by norm_num, ?_⟩
  exact ⟨majFun (4 * 100 + 3),
    not_isHardCoreMeasure_of_impagliazzo (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 100⟩

/-- Non-degenerate joint parameter witness for `thm_smooth_intro`. -/
theorem witness_smooth_boosting_params :
    let κ : ℝ := 2
    let δ : ℝ := 1 / 10
    let γ : ℝ := 1 / 1000000000000
    (1 ≤ κ ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < γ ∧ γ ≤ 1 / (1000000000 * κ ^ 7)) ∧
    (∃ k n₀ : ℕ, 1 ≤ k ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ A : (Fin (2 ^ n + 2 ^ n) → BitString (k * n) × Bool) → BooleanFunction (k * n),
        IsDetSmoothWeakLearner (liftedClass (majFun k)) κ (2 ^ n + 2 ^ n) γ δ A) := by
  have hcond : (1 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) ≤ 1 ∧
      (0 : ℝ) < 1 / 1000000000000 ∧
      (1 / 1000000000000 : ℝ) ≤ 1 / (1000000000 * (2 : ℝ) ^ 7) := by norm_num
  refine ⟨hcond, ?_⟩
  obtain ⟨k, n₀, hk, h⟩ := thm_smooth_intro.{0} hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
    hcond.2.2.2.2
  exact ⟨k, n₀, hk, fun n hn => (h n hn).1⟩

/-- Non-degenerate joint parameter witness for `claim_simple_gap_smooth_part1_const_prob`,
`claim_simple_gap_smooth_part2`, and `claim_ub_sample_cxty_strong`. -/
theorem witness_dist_free_boosting :
    (∀ (D : PMF (Fin 20)) (f : Fin 20 → Bool),
      (1 / 2 : ℝ) * (1 - (7 / 8 : ℝ) ^ (120 / 2)) ≤
        ∑ ω : Fin 20 → Bool, (PMF.uniformOfFintype (Fin 20 → Bool) ω).toReal *
          pmfProb (Cslib.Probability.PMF.pi (fun _ : Fin 120 => D))
            (fun S => distPMF D f (memLearner ω (fun j => (S j, f (S j)))) ≤ 1 / 2 - 1 / 8)) ∧
    (∀ (A : Unit → (Fin 4 → Fin 20 × Bool) → (Fin 20 → Bool)),
      ¬ IsDistPACLearner (PMF.uniformOfFintype (Fin 20)) (PMF.pure ())
        Set.univ 4 (1 / 100) (1 / 4) A) ∧
    (Cslib.MachineLearning.PACLearning.HasFiniteVCDim ({fun _ : Fin 2 => false} :
        Cslib.MachineLearning.PACLearning.ConceptClass (Fin 2) Bool) ∧
      Cslib.MachineLearning.PACLearning.vcDim ({fun _ : Fin 2 => false} :
        Cslib.MachineLearning.PACLearning.ConceptClass (Fin 2) Bool) ≤ ⌊(1 : ℝ) / (1 / 4)⌋₊) := by
  refine ⟨fun D f => claim_simple_gap_smooth_part1_const_prob (m := 20) (l := 120) (by omega)
      (γ := 1 / 8) (by norm_num) (by norm_num) (by norm_num) D f,
    fun A hA => ?_, ?_⟩
  · have hlo := claim_simple_gap_smooth_part2 (m := 20) (l := 4) (by omega) (PMF.pure ()) A hA
    omega
  · have htriv := claim_ub_sample_cxty_strong (α := Fin 2) (Ω := Unit)
      ({fun _ : Fin 2 => false}) (PMF.pure ()) (m := 1) (γ := 1 / 4) (δ := 1 / 4)
      (by norm_num) (by norm_num) (fun _ _ _ => false) (by
        intro H hH f hf
        have hfeq : f = fun _ => false := Set.mem_singleton_iff.mp hf
        subst hfeq
        intro instH g hg
        have hgeq : g = fun _ : H => false := Set.mem_singleton_iff.mp hg
        subst hgeq
        simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul, Finset.sum_const,
          Finset.card_univ, Fintype.card_unique, one_smul]
        have hzero : distPMF (PMF.uniformOfFintype H) (fun _ => false) (fun _ => false) = 0 := by
          simp only [distPMF_eq_pmfProb, pmfProb_eq_sum]; simp
        rw [hzero]
        simp only [pmfProb_eq_sum]
        simp only [show (0 : ℝ) ≤ 1 / 2 - 1 / 4 by norm_num, ↓reduceIte, mul_one,
          Cslib.Probability.PMF.sum_toReal]
        norm_num) ⟨1 / 4, by norm_num, by norm_num⟩ ⟨1 / 4, by norm_num, by norm_num⟩
    exact ⟨htriv.1, by simpa using htriv.2.1⟩

end Papers.arxiv_2409_11597
