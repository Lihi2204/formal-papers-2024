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
public import Papers.arxiv_2409_11597.Juntas
public import Papers.arxiv_2409_11597.Lifting
public import Papers.arxiv_2409_11597.MiddleLayer

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Boosting Sample-Complexity Lower Bound and Technical Tools (Section 8.1 & 8.2.1)

Formalization of the lower-bound and technical-tool results from Section 8 of `arXiv:2409.11597`
(`BoostingProofs.tex`):
* `cor_maj_covering` (`cor:maj-covering`): covering bound for any fixed hypothesis against a
  random `F ~ Lift_n(Maj_k)`.
* `lem_boosting_lower` (`lem:boosting-lower`): `Ω(k * 2^n)` sample-complexity lower bound for
  strong PAC learning `Lift_n(Maj_k)` over the uniform distribution (even for randomized learners).
* `cor_many_f_correlated_counterexample` and `cor_many_f_correlated` (`cor:many-f-correlated`):
  counterexample for even `k = 2, κ = 2` and repaired sharp lower bound
  `∑_i 𝔼_D[F(X) f_i(X^(i))] ≥ √k / (8 κ)` for `Odd k ∨ 2 κ ≤ √(k + 1)`.
* `fact_bin_large` (`fact:bin-large`): `Pr[Bin(n, p) ≥ 1] ≥ μ / (μ + 1)`.

## Main results

* `cor_maj_covering`
* `lem_boosting_lower`
* `cor_many_f_correlated_counterexample`
* `cor_many_f_correlated`
* `fact_bin_large`
-/

public section

namespace Papers.arxiv_2409_11597

open Finset Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF PaperLib.BooleanFunction
open scoped BigOperators ENNReal

/-! ### Covering bound and strong-learning lower bound (Section 8.1) -/

/-- **Corollary 8.2 (`cor:maj-covering`)**: for `k ≥ 200`, `n ≥ 1`, and any fixed hypothesis
`h : BooleanFunction (k * n)`, under independent uniform balanced inner functions
`f_1, ..., f_k : BooleanFunction n`,
`Pr_f[dist(h, Lift_n(Maj_k)(f)) ≤ 0.01] ≤ exp(-(k * 2^n / 150 - k))`. -/
theorem cor_maj_covering {k n : ℕ} (hk : 200 ≤ k) (hn : 1 ≤ n)
    (h_hyp : BooleanFunction (k * n)) :
    let h := 2 ^ (n - 1)
    have hN : 2 ^ n = 2 * h := by rw [← pow_succ', Nat.sub_add_cancel hn]
    let e : BitString n ≃ Fin (2 * h) := Fintype.equivFinOfCardEq (by simp [hN])
    let P_bal : PMF (BitString (2 * h)) :=
      PMF.uniformOfFinset (middleLayer h) (middleLayer_nonempty h)
    let toFun (w : BitString (2 * h)) : BooleanFunction n := fun x => w (e x)
    ((Cslib.Probability.PMF.pi (fun _ : Fin k => P_bal)).toOuterMeasure
      {w | unifDist h_hyp (liftedFun (majFun k) (fun i => toFun (w i))) ≤ 1 / 100}).toReal ≤
      Real.exp (-((k : ℝ) * (2 : ℝ) ^ n / 150 - (k : ℝ))) := by
  intro h hN e P_bal toFun
  have hcov := lem_each_circuit_covers_few_F_soft hn (majFun k) h_hyp (δ := (1 / 100 : ℝ))
  refine hcov.trans ?_
  refine Real.exp_le_exp.mpr ?_
  have hJ : k / 2 ≤ juntaComplexity (majFun k) (1 / 5) := by
    have hc1 : (2 : ℝ) ≤ (1 : ℝ) * Real.sqrt ((k : ℝ) + 1) := by
      have h4 : (4 : ℝ) ≤ (k : ℝ) + 1 := by
        have : (200 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hs : (2 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) ^ 2 = 4 by norm_num]
        exact Real.sqrt_le_sqrt h4
      linarith
    exact (claim_junta_size_loss hk hc1).2.1
  have hsoft1 : ((k / 2 : ℕ) : ℝ) / 2 ≤ softJuntaComplexity (majFun k) (1 / 20) := by
    have h1 := half_juntaComplexity_four_mul_le_softJuntaComplexity (majFun k)
      (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [show 4 * (1 / 20 : ℝ) = 1 / 5 by norm_num] at h1
    have hJ' : ((k / 2 : ℕ) : ℝ) ≤ (juntaComplexity (majFun k) (1 / 5) : ℝ) := by
      exact_mod_cast hJ
    linarith
  have hsoft2 : softJuntaComplexity (majFun k) (1 / 20) ≤
      softJuntaComplexity (majFun k) (2 * (1 / 100)) :=
    softJuntaComplexity_antitone (majFun k) (by norm_num) (by norm_num)
  have hk_half : (199 / 400 : ℝ) * (k : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by
    have hdiv : k ≤ 2 * (k / 2) + 1 := by omega
    have hdivR : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
    have hkR : (200 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hsoft_lb : (199 / 800 : ℝ) * (k : ℝ) ≤ softJuntaComplexity (majFun k) (2 * (1 / 100)) := by
    linarith
  have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  have hmul : (199 / 800 : ℝ) * (k : ℝ) * (2 : ℝ) ^ n ≤
      softJuntaComplexity (majFun k) (2 * (1 / 100)) * (2 : ℝ) ^ n :=
    mul_le_mul_of_nonneg_right hsoft_lb h2n
  have h199 : (k : ℝ) * (2 : ℝ) ^ n / 150 ≤ (199 / 800 : ℝ) * (k : ℝ) * (2 : ℝ) ^ n / 36 := by
    have hk2n : 0 ≤ (k : ℝ) * (2 : ℝ) ^ n := by positivity
    linarith
  linarith

/-- **Lemma 8.3 (`lem:boosting-lower`)**: for `k ≥ 200` and `n ≥ 9` (`2^n ≥ 512`), any randomized
learner `A` that PAC-learns `Lift_n(Maj_k)` over the uniform distribution on `BitString (k * n)` to
accuracy `0.99` with success probability at least `0.01` must use at least `k * 2^n / 300`
samples. -/
theorem lem_boosting_lower {Ω : Type*} [Fintype Ω] (Q : PMF Ω) {k n m : ℕ}
    (hk : 200 ≤ k) (hn : 9 ≤ n)
    (A : Ω → (Fin m → BitString (k * n) × Bool) → BooleanFunction (k * n))
    (hA : IsDistPACLearner (PMF.uniformOfFintype (BitString (k * n))) Q
      (liftedClass (majFun k)) m (1 / 100) (99 / 100) A) :
    (k : ℝ) * (2 : ℝ) ^ n / 300 ≤ (m : ℝ) := by
  classical
  have hn1 : 1 ≤ n := by omega
  let h := 2 ^ (n - 1)
  have hN : 2 ^ n = 2 * h := by rw [← pow_succ', Nat.sub_add_cancel hn1]
  let e : BitString n ≃ Fin (2 * h) := Fintype.equivFinOfCardEq (by simp [hN])
  let P_bal : PMF (BitString (2 * h)) :=
    PMF.uniformOfFinset (middleLayer h) (middleLayer_nonempty h)
  let toFun (w : BitString (2 * h)) : BooleanFunction n := fun x => w (e x)
  let P := Cslib.Probability.PMF.pi (fun _ : Fin k => P_bal)
  let U := PMF.uniformOfFintype (BitString (k * n))
  let Um := Cslib.Probability.PMF.pi (fun _ : Fin m => U)
  have hbal_supp : ∀ w ∈ P.support, liftedFun (majFun k) (fun i => toFun (w i)) ∈
      liftedClass (majFun k) := by
    intro w hw
    refine ⟨fun i => toFun (w i), fun i => ?_, rfl⟩
    have hmem := (mem_support_pi_iff _ w).mp hw i
    rw [PMF.mem_support_uniformOfFinset_iff] at hmem
    rw [isBalanced_iff, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hN]
    have hwt : weight (toFun (w i)) = weight (w i) := by
      unfold weight toFun
      exact Finset.card_bij (fun x _ => e x)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun j hj => ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hj).2⟩, e.apply_symm_apply j⟩)
    rw [hwt, (Finset.mem_filter.mp hmem).2]
  -- Average the PAC guarantee over `w ~ P`.
  have havg_ge : (1 / 100 : ℝ) ≤
      ∑ w : Fin k → BitString (2 * h), (P w).toReal *
        ∑ ω : Ω, (Q ω).toReal *
          pmfProb Um (fun S =>
            distPMF U (liftedFun (majFun k) (fun i => toFun (w i)))
              (A ω (fun j => (S j, liftedFun (majFun k) (fun i => toFun (w i)) (S j)))) ≤
                1 / 100) := by
    have hpt : ∀ w : Fin k → BitString (2 * h),
        (P w).toReal * (1 / 100 : ℝ) ≤
          (P w).toReal *
            ∑ ω : Ω, (Q ω).toReal *
              pmfProb Um (fun S =>
                distPMF U (liftedFun (majFun k) (fun i => toFun (w i)))
                  (A ω (fun j => (S j, liftedFun (majFun k) (fun i => toFun (w i)) (S j)))) ≤
                    1 / 100) := by
      intro w
      by_cases hw : w ∈ P.support
      · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have h := hA (liftedFun (majFun k) (fun i => toFun (w i))) (hbal_supp w hw)
        linarith
      · have h0 : (P w).toReal = 0 := by
          rw [PMF.mem_support_iff, not_not] at hw
          simp [hw]
        simp [h0]
    calc (1 / 100 : ℝ)
        = ∑ w : Fin k → BitString (2 * h), (P w).toReal * (1 / 100 : ℝ) := by
            rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun w _ => hpt w
  -- Swap sums to `ω`, `S`, then `w`, and bound each `(ω, S)` by union over `2^m` labelings.
  have hswap :
      (∑ w : Fin k → BitString (2 * h), (P w).toReal *
        ∑ ω : Ω, (Q ω).toReal *
          pmfProb Um (fun S =>
            distPMF U (liftedFun (majFun k) (fun i => toFun (w i)))
              (A ω (fun j => (S j, liftedFun (majFun k) (fun i => toFun (w i)) (S j)))) ≤
                1 / 100)) =
      ∑ ω : Ω, (Q ω).toReal *
        ∑ S : Fin m → BitString (k * n), (Um S).toReal *
          ∑ w : Fin k → BitString (2 * h), (P w).toReal *
            (if unifDist (A ω (fun j => (S j, liftedFun (majFun k) (fun i => toFun (w i)) (S j))))
                (liftedFun (majFun k) (fun i => toFun (w i))) ≤ 1 / 100 then (1 : ℝ) else 0) := by
    trans ∑ w : Fin k → BitString (2 * h), ∑ ω : Ω, ∑ S : Fin m → BitString (k * n),
        (P w).toReal * ((Q ω).toReal * ((Um S).toReal *
          (if unifDist (A ω (fun j => (S j, liftedFun (majFun k) (fun i => toFun (w i)) (S j))))
              (liftedFun (majFun k) (fun i => toFun (w i))) ≤ 1 / 100 then (1 : ℝ) else 0)))
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [pmfProb_eq_sum]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only [U]
      have hd : distPMF (PMF.uniformOfFintype (BitString (k * n)))
          (liftedFun (majFun k) (fun i => toFun (w i)))
          (A ω (fun j => (S j, liftedFun (majFun k) (fun i => toFun (w i)) (S j)))) =
          unifDist (A ω (fun j => (S j, liftedFun (majFun k) (fun i => toFun (w i)) (S j))))
            (liftedFun (majFun k) (fun i => toFun (w i))) := by
        rw [distPMF_uniform_eq_unifDist]; simp only [unifDist_eq_hammingDist]; rw [hammingDist_comm]
      simp only [hd]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => by ring
  -- For fixed `(ω, S)`, the inner sum over `w` is at most `2^m * exp(-(k * 2^n / 150 - k))`.
  have hinner (ω : Ω) (S : Fin m → BitString (k * n)) :
      (∑ w : Fin k → BitString (2 * h), (P w).toReal *
        (if unifDist (A ω (fun j => (S j, liftedFun (majFun k) (fun i => toFun (w i)) (S j))))
            (liftedFun (majFun k) (fun i => toFun (w i))) ≤ 1 / 100 then (1 : ℝ) else 0)) ≤
      (2 : ℝ) ^ m * Real.exp (-((k : ℝ) * (2 : ℝ) ^ n / 150 - (k : ℝ))) := by
    let h_y (y : BitString m) : BooleanFunction (k * n) := A ω (fun j => (S j, y j))
    have hpt (w : Fin k → BitString (2 * h)) :
        (if unifDist (A ω (fun j => (S j, liftedFun (majFun k) (fun i => toFun (w i)) (S j))))
            (liftedFun (majFun k) (fun i => toFun (w i))) ≤ 1 / 100 then (1 : ℝ) else 0) ≤
        ∑ y : BitString m,
          if unifDist (h_y y) (liftedFun (majFun k) (fun i => toFun (w i))) ≤ 1 / 100
          then (1 : ℝ) else 0 := by
      let y₀ : BitString m := fun j => liftedFun (majFun k) (fun i => toFun (w i)) (S j)
      have hsingle := Finset.single_le_sum (f := fun y : BitString m =>
        if unifDist (h_y y) (liftedFun (majFun k) (fun i => toFun (w i))) ≤ 1 / 100
        then (1 : ℝ) else 0)
        (fun y _ => by split_ifs <;> norm_num) (Finset.mem_univ y₀)
      simpa [h_y, y₀] using hsingle
    calc (∑ w : Fin k → BitString (2 * h), (P w).toReal *
            (if unifDist (A ω (fun j => (S j, liftedFun (majFun k) (fun i => toFun (w i)) (S j))))
                (liftedFun (majFun k) (fun i => toFun (w i))) ≤ 1 / 100 then (1 : ℝ) else 0))
        ≤ ∑ w : Fin k → BitString (2 * h), (P w).toReal *
            ∑ y : BitString m,
              if unifDist (h_y y) (liftedFun (majFun k) (fun i => toFun (w i))) ≤ 1 / 100
              then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpt w) ENNReal.toReal_nonneg
      _ = ∑ y : BitString m,
            ∑ w : Fin k → BitString (2 * h), (P w).toReal *
              (if unifDist (h_y y) (liftedFun (majFun k) (fun i => toFun (w i))) ≤ 1 / 100
              then (1 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ y : BitString m, Real.exp (-((k : ℝ) * (2 : ℝ) ^ n / 150 - (k : ℝ))) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hmeas :
              (∑ w : Fin k → BitString (2 * h), (P w).toReal *
                (if unifDist (h_y y) (liftedFun (majFun k) (fun i => toFun (w i))) ≤ 1 / 100
                then (1 : ℝ) else 0)) =
              (P.toOuterMeasure
                {w | unifDist (h_y y) (liftedFun (majFun k) (fun i => toFun (w i))) ≤
                  1 / 100}).toReal := by
            rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
            refine Finset.sum_congr rfl fun w _ => ?_
            simp only [Set.mem_ofPred_eq]
            split_ifs <;> ring
          rw [hmeas]
          exact cor_maj_covering hk hn1 (h_y y)
      _ = (2 : ℝ) ^ m * Real.exp (-((k : ℝ) * (2 : ℝ) ^ n / 150 - (k : ℝ))) := by
          simp [Fintype.card_bool, Fintype.card_fin]
  have hupper :
      (1 / 100 : ℝ) ≤ (2 : ℝ) ^ m * Real.exp (-((k : ℝ) * (2 : ℝ) ^ n / 150 - (k : ℝ))) := by
    rw [hswap] at havg_ge
    refine havg_ge.trans ?_
    calc ∑ ω : Ω, (Q ω).toReal *
            ∑ S : Fin m → BitString (k * n), (Um S).toReal *
              ∑ w : Fin k → BitString (2 * h), (P w).toReal *
                (if unifDist (A ω (fun j => (S j,
                  liftedFun (majFun k) (fun i => toFun (w i)) (S j))))
                    (liftedFun (majFun k) (fun i => toFun (w i))) ≤ 1 / 100 then (1 : ℝ) else 0)
        ≤ ∑ ω : Ω, (Q ω).toReal *
            ∑ S : Fin m → BitString (k * n), (Um S).toReal *
              ((2 : ℝ) ^ m * Real.exp (-((k : ℝ) * (2 : ℝ) ^ n / 150 - (k : ℝ)))) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun S _ =>
                mul_le_mul_of_nonneg_left (hinner ω S) ENNReal.toReal_nonneg)
              ENNReal.toReal_nonneg
      _ = (2 : ℝ) ^ m * Real.exp (-((k : ℝ) * (2 : ℝ) ^ n / 150 - (k : ℝ))) := by
          simp_rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  -- Take logarithms: `1/100 ≤ exp(m * log 2 - (k * 2^n / 150 - k))`.
  have hlog : (k : ℝ) * (2 : ℝ) ^ n / 150 - (k : ℝ) - 7 ≤ (m : ℝ) := by
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    have h100 : Real.exp (-7 : ℝ) < (1 / 100 : ℝ) := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he7 : (128 : ℝ) ≤ Real.exp 7 := by
        calc (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
          _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he1 7
          _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
      rw [Real.exp_neg]
      rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
      linarith
    have hexp_eq :
        (2 : ℝ) ^ m * Real.exp (-((k : ℝ) * (2 : ℝ) ^ n / 150 - (k : ℝ))) =
          Real.exp ((m : ℝ) * Real.log 2 - ((k : ℝ) * (2 : ℝ) ^ n / 150 - (k : ℝ))) := by
      rw [Real.exp_sub, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
        mul_comm (Real.log 2), Real.exp_neg, ← div_eq_mul_inv]
    rw [hexp_eq] at hupper
    have hlt : Real.exp (-7 : ℝ) <
        Real.exp ((m : ℝ) * Real.log 2 - ((k : ℝ) * (2 : ℝ) ^ n / 150 - (k : ℝ))) :=
      lt_of_lt_of_le h100 hupper
    have hexp_lt := Real.exp_lt_exp.mp hlt
    have hm_log : (m : ℝ) * Real.log 2 ≤ (m : ℝ) := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    linarith
  have hkR : (200 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2nR : (512 : ℝ) ≤ (2 : ℝ) ^ n := by
    have h29 : (2 : ℕ) ^ 9 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have : (512 : ℕ) ≤ 2 ^ n := by norm_num at h29; exact h29
    exact_mod_cast this
  nlinarith

/-! ### Technical tools for the smooth boosting upper bound (Section 8.2.1) -/

/-- **Counterexample to the literal even-`k` statement of Corollary 8.4 (`cor:many-f-correlated`)**:
for `k = 2`, `n = 1`, `κ = 2`, the lifted majority `F = Lift_1(Maj_2)(x ↦ x 0, x ↦ x 0)` and the
`2`-smooth distribution `D` uniform on the two inputs with `X^(0) ≠ X^(1)` give total correlation
`∑_i 𝔼_D[F(X) f_i(X^(i))] = 0`. -/
theorem cor_many_f_correlated_counterexample :
    ∃ (f : Fin 2 → BooleanFunction 1) (D : PMF (BitString (2 * 1))),
      (∀ i, IsBalanced (f i)) ∧ IsKappaSmooth (2 : ℝ) D ∧
      ∑ i : Fin 2, advantage D (liftedFun (majFun 2) f) (fun X => f i (blockOf X i)) = 0 := by
  let f₀ : BooleanFunction 1 := fun x => x 0
  let f : Fin 2 → BooleanFunction 1 := fun _ => f₀
  have hbal : ∀ i, IsBalanced (f i) := fun _ => by
    rw [isBalanced_iff, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    decide
  let X₁ : BitString (2 * 1) := ![false, true]
  let X₂ : BitString (2 * 1) := ![true, false]
  let S : Finset (BitString (2 * 1)) := {X₁, X₂}
  have hne : X₁ ≠ X₂ := by
    intro h; have := congrFun h 0; simp [X₁, X₂] at this
  have hS_ne : S.Nonempty := ⟨X₁, by simp [S]⟩
  have hS_card : S.card = 2 := Finset.card_pair hne
  let D : PMF (BitString (2 * 1)) := PMF.uniformOfFinset S hS_ne
  refine ⟨f, D, hbal, ?_, ?_⟩
  · intro X
    rw [PMF.uniformOfFinset_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    split_ifs
    · rw [hS_card, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      norm_num
    · rw [ENNReal.toReal_zero]
      positivity
  · have hblk (X : BitString (2 * 1)) (i : Fin 2) : f i (blockOf X i) = X ⟨i.val, by omega⟩ := by
      simp [f, f₀, blockOf_eq, blockEquiv_eq, finProdFinEquiv]
    have hsum_X (X : BitString (2 * 1)) (hX : X ∈ S) :
        ∑ i : Fin 2, signVal (f i (blockOf X i)) = 0 := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl <;>
        simp [hblk, X₁, X₂, Fin.sum_univ_two, signVal]
    have havg :
        (∑ i : Fin 2, advantage D (liftedFun (majFun 2) f) (fun X => f i (blockOf X i))) =
          pmfExpect D (fun X => |∑ i : Fin 2, signVal (f i (blockOf X i))|) := by
      simp only [advantage_eq_pmfExpect, pmfExpect_eq_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul, mul_comm _ (signVal (liftedFun (majFun 2) f X))]
      exact congrArg ((D X).toReal * ·)
        (signVal_majFun_mul_sum_signVal 2 (fun i => f i (blockOf X i)))
    rw [havg]
    simp only [pmfExpect_eq_sum]
    refine Finset.sum_eq_zero fun X _ => ?_
    by_cases hX : X ∈ S
    · rw [hsum_X X hX, abs_zero, mul_zero]
    · simp [D, PMF.uniformOfFinset_apply, hX]

/-- **Corollary 8.4 (`cor:many-f-correlated`, repaired sharp version)**: for `k ≥ 1`, `n ≥ 1`,
`κ ≥ 1`, `F = Lift_n(Maj_k)(f)` with balanced `f_i`, and any `κ`-smooth distribution `D` over
`BitString (k * n)` satisfying `Odd k ∨ 2 * κ ≤ √(k + 1)`,
`∑_{i=1}^k 𝔼_D[F(X) f_i(X^(i))] ≥ √k / (8 * κ)`. -/
theorem cor_many_f_correlated {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (f : Fin k → BooleanFunction n) (hf : ∀ i, IsBalanced (f i))
    {κ : ℝ} (D : PMF (BitString (k * n))) (hD : IsKappaSmooth κ D)
    (hnd : Odd k ∨ 2 * κ ≤ Real.sqrt (k + 1)) :
    Real.sqrt k / (8 * κ) ≤
      ∑ i : Fin k, advantage D (liftedFun (majFun k) f) (fun X => f i (blockOf X i)) := by
  have hκ : 0 < κ := by
    have hsum : (1 : ℝ) ≤ κ := by
      have h1 : (1 : ℝ) ≤ ∑ _X : BitString (k * n), κ / (Fintype.card (BitString (k * n)) : ℝ) :=
        calc (1 : ℝ) = ∑ X : BitString (k * n), (D X).toReal :=
              (Cslib.Probability.PMF.sum_toReal D).symm
          _ ≤ _ := Finset.sum_le_sum fun X _ => hD X
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel₀ _ (by positivity)] at h1
      exact h1
    linarith
  have hdens : HasDensity (1 / κ) (inducedDist f D) :=
    prop_induce hn f hf D
      ((hasDensity_iff_isKappaSmooth (by positivity : 0 < 1 / κ) D).mpr
        (by simpa [one_div_one_div] using hD))
  have hnd' : Odd k ∨ 2 ≤ (1 / κ) * Real.sqrt (k + 1) :=
    hnd.imp id fun h => by
      rw [one_div_mul_eq_div, le_div_iff₀ hκ]
      linarith
  have hcm := claim_maj_easy hk (inducedDist f D) hdens hnd'
  have hpush (i : Fin k) :
      advantage (inducedDist f D) (majFun k) (fun y => y i) =
        advantage D (liftedFun (majFun k) f) (fun X => f i (blockOf X i)) := by
    simp only [advantage_eq_pmfExpect, pmfExpect_eq_sum, inducedDist_eq_map, liftedFun_apply]
    exact PMF.sum_map_mul D (fun X j => f j (blockOf X j))
      (fun y => signVal (y i) * signVal (majFun k y))
  simp_rw [hpush] at hcm
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hsqrt_pos : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hmul := mul_le_mul_of_nonneg_left hcm hk_pos.le
  have hL : (k : ℝ) * (1 / κ / (8 * Real.sqrt k)) = Real.sqrt k / (8 * κ) := by
    have hsq : Real.sqrt k * Real.sqrt k = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    field_simp
    nlinarith [hsq]
  have hR : (k : ℝ) * ((1 / (k : ℝ)) *
      ∑ i : Fin k, advantage D (liftedFun (majFun k) f) (fun X => f i (blockOf X i))) =
      ∑ i : Fin k, advantage D (liftedFun (majFun k) f) (fun X => f i (blockOf X i)) := by
    field_simp
  linarith

/-- **Fact 8.5 (`fact:bin-large`)**: for `a ~ Bin(n, p)` with `p ∈ [0, 1]` and mean `μ = n * p`,
`Pr[a ≥ 1] = 1 - (1 - p)^n ≥ μ / (μ + 1)`. -/
theorem fact_bin_large (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((n : ℝ) * p) / ((n : ℝ) * p + 1) ≤ 1 - (1 - p) ^ n := by
  set μ : ℝ := (n : ℝ) * p
  have hμ0 : 0 ≤ μ := by positivity
  have h1 : (1 - p) ^ n ≤ Real.exp (-μ) := by
    calc (1 - p) ^ n ≤ (Real.exp (-p)) ^ n :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) n
      _ = Real.exp (-μ) := by
          rw [← Real.exp_nat_mul]
          congr 1; dsimp [μ]; ring
  have h2 : Real.exp (-μ) ≤ 1 / (μ + 1) := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos μ) (by positivity)]
    linarith [Real.add_one_le_exp μ]
  have h3 : (1 - p) ^ n ≤ 1 / (μ + 1) := h1.trans h2
  have h4 : 1 - 1 / (μ + 1) = μ / (μ + 1) := by
    have hne : μ + 1 ≠ 0 := by positivity
    field_simp; ring
  linarith

end Papers.arxiv_2409_11597
