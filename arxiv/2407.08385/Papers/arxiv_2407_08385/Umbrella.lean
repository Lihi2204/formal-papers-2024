module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Chandrima Kayal, Rajat
   Mittal, Manaswi Paraashar, Nitin Saurabh, "Approximate Degree Composition for Recursive
   Functions", arXiv:2407.08385, https://arxiv.org/abs/2407.08385. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08385.AndOrSimulation
public import Papers.arxiv_2407_08385.BelovsSpanProgram
public import Papers.arxiv_2407_08385.Defs
public import Papers.arxiv_2407_08385.DualityAndErrorReduction
public import Papers.arxiv_2407_08385.FullSignDegree
public import Papers.arxiv_2407_08385.MajorityAmplification
public import Papers.arxiv_2407_08385.MajorityFormulas
public import Papers.arxiv_2407_08385.OneSided
public import Papers.arxiv_2407_08385.Paturi
public import Papers.arxiv_2407_08385.PromiseComposition
public import Papers.arxiv_2407_08385.RecursiveComposition
public import Papers.arxiv_2407_08385.Robustification
public import Papers.arxiv_2407_08385.SignDegreeCounting
public import Papers.arxiv_2407_08385.SpanProgram
public import Papers.arxiv_2407_08385.SpectralSensitivity
public import Papers.arxiv_2407_08385.SymmetricComposition
public import Papers.arxiv_2407_08385.TreeUpperBounds
import Papers.arxiv_2407_08385.ChebyshevMatrixLipschitz

/-!
# Approximate Degree Composition for Recursive Functions (`arXiv:2407.08385`)

Root module for the Lean 4 formalization of *Approximate Degree Composition for Recursive
Functions* by Sourav Chakraborty, Chandrima Kayal, Rajat Mittal, Manaswi Paraashar, and Nitin
Saurabh (`arXiv:2407.08385`).

All 43 compiled definitions and theorems of the paper are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorem axioms, using canonical
`Mathlib`, `Cslib`, and `CslibFrontier` carriers. The approximate-degree lower-bound companion of
Corollary 3.4 takes the open conjecture `SpectralSensitivityLinearInApproxDegree`
(`λ(f) = O(adeg(f))`) explicitly, while Corollary 3.6 (`corollary_3_6_andOr_adeg_ub`,
`corollary_3_6_andOr_adeg_lb`, `corollary_3_6_andOr_quantum_lb`) and the quantum query lower
bound and approximate-degree upper bound for Corollary 3.4 are proved unconditionally.

## Main results re-exported

* **Theorem 1.1**: `theorem_1_1_outer`, `theorem_1_1_outer_polylog`, `theorem_1_1_inner`,
  `theorem_1_1_inner_polylog` (approximate degree composition for recursive functions `h^d`).
* **Theorem 1.2**: `theorem_1_2_recMaj_inner`, `theorem_1_2_recMaj_outer`,
  `theorem_1_2_andOr_inner`, `theorem_1_2_andOr_outer` (`Maj_3^d` and `(AND_2 ∘ OR_2)^d`).
* **Lemma 1.3**: `lemma_1_3_maj_amplification` (majority hardness amplification).
* **Section 2**: `lemma_2_4_error_reduction`, `approxDegree_ge_iff_dual`,
  `theorem_2_6_robust_comp`, `theorem_2_8_sherstov_robustification`,
  `multilinearExt_isRobustApproxOnUnitCube`, `theorem_2_10_symmetric_outer`,
  `theorem_2_11_goldreich_maj`, `theorem_2_12_valiant_maj`.
* **Section 3**: `lemma_3_3_lambda_recMaj`, `corollary_3_4_recMaj_adeg_ub`,
  `corollary_3_4_recMaj_quantum_lb`, `corollary_3_4_recMaj_adeg_lb_of_linear`,
  `lemma_3_5_lambda_andOr`, `corollary_3_6_andOr_adeg_ub`, `corollary_3_6_andOr_adeg_lb`,
  `corollary_3_6_andOr_quantum_lb`, `corollary_3_6_andOr_adeg_lb_of_linear`,
  `lemma_3_7_avg_mu_1`–`lemma_3_10_approx_f`, `IsProjection.approxDegree_le`.
* **Section 4**: `lemma_4_1_simulate_and_or`, `lemma_4_2_structure_boolean`,
  `claim_4_3_monotone_repaired`, `claim_4_3_counterexample_and2`.
* **Section 5**: `lemma_5_1_full_sign_degree_amplifier`, `theorem_5_2_full_sign_degree_comp`,
  `lemma_5_3_amp_avg_mu`–`lemma_5_5_blockAvgOp_approx`, `corollary_5_6_high_error_inner`,
  `corollary_5_7_sign_degree_inner`, `theorem_5_8_almost_all_high_sign_degree`,
  `theorem_5_9_recursive_full_sign_degree_comp`.
* **Appendix A**: `lemma_A_3_odeg_char`, `corollary_A_4_onesided_amp`,
  `observation_A_5_and_amplification`.
-/

public section

namespace Papers.arxiv_2407_08385

open Cslib Cslib.BitString Cslib.QueryComplexity

/-! ### Unconditional non-degenerate joint-hypothesis witnesses -/

/-- Non-degenerate 3-bit witness (`Maj_3`) satisfying all hypotheses of Theorems 1.1(1)–(2),
Lemma 4.1, and Lemma 4.2. -/
theorem nonvacuity_maj3 :
    DependsOnAll maj3 ∧ maj3 ≠ threshold 3 1 ∧ maj3 ≠ threshold 3 3 := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · fin_cases i
    · refine ⟨![false, true, false], ?_⟩
      change maj3 (Function.update ![false, true, false] 0 true) ≠ maj3 ![false, true, false]
      rw [maj3_apply, maj3_apply]; decide
    · refine ⟨![true, false, false], ?_⟩
      change maj3 (Function.update ![true, false, false] 1 true) ≠ maj3 ![true, false, false]
      rw [maj3_apply, maj3_apply]; decide
    · refine ⟨![true, false, false], ?_⟩
      change maj3 (Function.update ![true, false, false] 2 true) ≠ maj3 ![true, false, false]
      rw [maj3_apply, maj3_apply]; decide
  · intro h
    have hval := congrFun h ![true, false, false]
    rw [maj3_apply, threshold_one_right] at hval
    have h0 : ∀ i : Fin 3, ![true, false, false] i = false := by simpa using hval
    have := h0 0; cases this
  · intro h
    have hval := congrFun h ![true, true, false]
    rw [maj3_apply, threshold_self] at hval
    have h0 : ∀ i : Fin 3, ![true, true, false] i = true := by simpa using hval
    have := h0 2; cases this

/-- Non-degenerate 4-bit witness (`AND_2 ∘ OR_2`) satisfying all hypotheses of Theorems 1.1(1)–(2),
Lemma 4.1, and Lemma 4.2. -/
theorem nonvacuity_andOr2 :
    DependsOnAll andOr2 ∧ andOr2 ≠ threshold 4 1 ∧ andOr2 ≠ threshold 4 4 := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · fin_cases i
    · refine ⟨![false, false, true, false], ?_⟩
      change andOr2 (Function.update ![false, false, true, false] 0 true) ≠
        andOr2 ![false, false, true, false]
      rw [andOr2_apply, andOr2_apply]; decide
    · refine ⟨![false, false, true, false], ?_⟩
      change andOr2 (Function.update ![false, false, true, false] 1 true) ≠
        andOr2 ![false, false, true, false]
      rw [andOr2_apply, andOr2_apply]; decide
    · refine ⟨![true, false, false, false], ?_⟩
      change andOr2 (Function.update ![true, false, false, false] 2 true) ≠
        andOr2 ![true, false, false, false]
      rw [andOr2_apply, andOr2_apply]; decide
    · refine ⟨![true, false, false, false], ?_⟩
      change andOr2 (Function.update ![true, false, false, false] 3 true) ≠
        andOr2 ![true, false, false, false]
      rw [andOr2_apply, andOr2_apply]; decide
  · intro h
    have hval := congrFun h ![true, false, false, false]
    rw [andOr2_apply, threshold_one_right] at hval
    have h0 : ∀ i : Fin 4, ![true, false, false, false] i = false := by simpa using hval
    have := h0 0; cases this
  · intro h
    have hval := congrFun h ![true, false, true, false]
    rw [andOr2_apply, threshold_self] at hval
    have h0 : ∀ i : Fin 4, ![true, false, true, false] i = true := by simpa using hval
    have := h0 1; cases this

/-- Non-degenerate symmetric witness (`threshold 4 2`) for Theorem 2.10 and Paturi's upper bound. -/
theorem nonvacuity_symmetric_threshold :
    IsSymmetric (threshold 4 2) ∧
      ∃ x y : BitString 4, threshold 4 2 x ≠ threshold 4 2 y := by
  refine ⟨isSymmetric_threshold 4 2, ![false, false, false, false], ![true, true, false, false], ?_⟩
  simp only [threshold_apply]
  decide

/-- Non-degenerate full sign-degree witness (`PARITY_3`) for Lemma 5.1, Theorem 5.2, and
Theorem 5.9. -/
theorem nonvacuity_full_sign_degree_parity :
    DependsOnAll (parity 3) ∧ signDegree (parity 3) = 3 := by
  refine ⟨fun i => ?_, signDegree_parity 3⟩
  fin_cases i
  · refine ⟨![false, false, false], ?_⟩
    change parity 3 (Function.update ![false, false, false] 0 true) ≠
      parity 3 ![false, false, false]
    decide
  · refine ⟨![false, false, false], ?_⟩
    change parity 3 (Function.update ![false, false, false] 1 true) ≠
      parity 3 ![false, false, false]
    decide
  · refine ⟨![false, false, false], ?_⟩
    change parity 3 (Function.update ![false, false, false] 2 true) ≠
      parity 3 ![false, false, false]
    decide

end Papers.arxiv_2407_08385
