module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuh-Hwa Franklin Liu and Su-Chuan Shih,
   "Algorithms for Multi-Criteria Decision-Making and Efficiency Analysis Problems",
   arXiv:2406.06090 (v1), https://arxiv.org/abs/2406.06090v1.
   Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2406_06090.SuperEfficiency
public import Papers.arxiv_2406_06090.TScModel

/-!
# Super-Efficiency Benchmarks, Geometry, and Counterexamples (sPT and sTSc)

Worked-example witness, statement-discrepancy counterexamples, reference-peer benchmark identities,
adjusted super-efficiency unit convergence, and 2D triangle vector decompositions for the `sPT`
and `sTSc` super-efficiency models of Liu and Shih (2024), `arXiv:2406.06090v1`, Section 3.

## Main declarations

- **Statement-discrepancy counterexamples**: `exists_literal_sptPrimal_infeasible_or_unbounded`,
  `exists_spt_zero_pvInput_counterexample`, `exists_stsc_neg_efficiency_counterexample`,
  `exists_spt_zero_pvOutput_counterexample`, `exists_stsc_superAvOutput_counterexample`,
  `exists_spt_benchmark_ne_peerSum`.
- **Benchmarks & positivity**: `spt_peerSumInput_le_benchmark`, `spt_peerSumOutput_eq_benchmark`,
  `firstSICScalar_eq_sum_erase_of_isSPTDualFeasible`, `sptBenchmarkInput_pos_of_isSTScDualFeasible`,
  `sptBenchmarkOutput_pos_of_isSTScDualFeasible`, `peerSumInput_pos_of_isSTScDualFeasible`,
  `peerSumOutput_pos_of_isSTScDualFeasible`, `spt_peerSumInput_eq_benchmark_of_pos_v`,
  `stsc_peerSumInput_eq_benchmark_of_pos_v`, `exists_pos_pi_of_isSPTDualOptimal`.
- **Adjusted super-efficiency = 1**: `spt_adjusted_dualOptimal`, `spt_adjusted_zero_gap`,
  `spt_adjusted_efficiency_eq_one`, `spt_peerAdjusted_efficiency_eq_one`,
  `stsc_adjusted_dualOptimal`, `stsc_adjusted_zero_gap`, `stsc_adjusted_efficiency_eq_one`,
  `stsc_peerAdjusted_zero_gap`, `stsc_peerAdjusted_efficiency_eq_one`.
- **2D super-efficiency triangle**: `stscPointB`, `stscAnchorPoint`, `stscVectorAPToB`,
  `stsc_triangle_decomposition`.

## Source correspondence

`main.tex` (`arXiv:2406.06090v1`):
- `\label{Eq:60}`–`\label{Eq:61}`, Table 3: `exists_literal_sptPrimal_infeasible_or_unbounded`.
- `\label{Eq:63}`, `\label{thm:6}`, `\label{Eq:66}`: `exists_spt_zero_pvOutput_counterexample`,
  `exists_spt_zero_pvInput_counterexample`.
- `\label{Eq:68}`–`\label{Eq:69}`: `spt_peerSumInput_le_benchmark`,
  `spt_peerSumOutput_eq_benchmark`, `firstSICScalar_eq_sum_erase_of_isSPTDualFeasible`,
  `spt_peerSumInput_eq_benchmark_of_pos_v`, `exists_pos_pi_of_isSPTDualOptimal`,
  `exists_spt_benchmark_ne_peerSum`, `spt_adjusted_dualOptimal`, `spt_adjusted_zero_gap`,
  `spt_adjusted_efficiency_eq_one`, `spt_peerAdjusted_efficiency_eq_one`.
- `\label{Eq:82}`–`\label{Eq:84}`, `\label{thm:7}`: `exists_stsc_neg_efficiency_counterexample`,
  `exists_stsc_superAvOutput_counterexample`.
- `\label{thm:8}`, `\label{Eq:85}`: `sptBenchmarkInput_pos_of_isSTScDualFeasible`,
  `sptBenchmarkOutput_pos_of_isSTScDualFeasible`, `peerSumInput_pos_of_isSTScDualFeasible`,
  `peerSumOutput_pos_of_isSTScDualFeasible`, `stsc_peerSumInput_eq_benchmark_of_pos_v`,
  `stsc_adjusted_dualOptimal`, `stsc_adjusted_zero_gap`,
  `stsc_adjusted_efficiency_eq_one`, `stsc_peerAdjusted_zero_gap`,
  `stsc_peerAdjusted_efficiency_eq_one`, `exists_stsc_superAvOutput_counterexample`.
- `\label{sec:3.3}`, `\label{thm:9}`, `\label{Eq:86}`–`\label{Eq:89}`: `stscPointB`,
  `stscAnchorPoint`, `stscVectorAPToB`, `stsc_triangle_decomposition` (using `vecSlope` from
  `TScModel`).

## Formulation notes

1. **Reversed primal virtual-price bounds (`\label{Eq:60}`–`\label{Eq:61}`)**: the literal lower
   bounds `τ ≤` exclude Table 3's `dmuB` `sPT-II` solution
   (`exists_literal_sptPrimal_infeasible_or_unbounded`).
2. **Vanishing `pvInput` and ray-collinear `pvOutput = 0` (`\label{Eq:63}`, `\label{thm:6}`,
   `\label{Eq:66}`)**: every optimal `sPT` primal can have `pvInput = 0` and `ptEfficiency = 0`
   (`exists_spt_zero_pvInput_counterexample`), and a ray-collinear PT-efficient DMU with
   `tapObj = 0` admits `(v, u) = (0, 0)` with `pvOutput = 0`
   (`exists_spt_zero_pvOutput_counterexample`).
3. **Input slack (`\label{Eq:68}`, `\label{Eq:85}`)**: `peerSumInput < sptBenchmarkInput` can hold
   strictly (`exists_spt_benchmark_ne_peerSum`), with equality forced when `0 < v i`
   (`spt_peerSumInput_eq_benchmark_of_pos_v`).
4. **Sign of `superAvInput` and `superAvOutput` (`\label{Eq:82}`–`\label{Eq:84}`, `\label{thm:7}`,
   `\label{thm:8}`)**: `superAvInput < 0` and `stscEfficiency < 0` can occur at the unique optimum
   (`exists_stsc_neg_efficiency_counterexample`), while sign-unrestricted `u` allows
   `superAvOutput < 0` in Step I and `superAvOutput = 0` after benchmark adjustment
   (`exists_stsc_superAvOutput_counterexample`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2406_06090.VirtualGapAnalysis

/-! ### 1. Worked-Example Witness & Statement-Discrepancy Counterexamples -/

section Counterexamples

private noncomputable def dmuBSPTPi : Fin 6 → ℝ := fun j ↦ if j = dmuA then 29 / 120 else 0
private def dmuBSPTQ : Fin 2 → ℝ := 0
private noncomputable def dmuBSPTP : Fin 2 → ℝ :=
  fun r ↦ if r = 0 then 29557 / 68040 else 7867 / 10680
private noncomputable def dmuBSPTV : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 86551 / 3027780
private noncomputable def dmuBSPTU : Fin 2 → ℝ := fun r ↦ if r = 0 then 1 / 567 else 1 / 89

private lemma sum_erase_dmuB_mul_dmuBSPTPi (f : Fin 6 → ℝ) :
    (∑ j ∈ Finset.univ.erase dmuB, f j * dmuBSPTPi j) = f dmuA * (29 / 120) := by
  rw [Finset.sum_eq_single dmuA (fun j _ hja ↦ by simp [dmuBSPTPi, hja])
    (fun h ↦ absurd (by decide : dmuA ∈ Finset.univ.erase dmuB) h)]; simp [dmuBSPTPi]

private lemma dmuBSPT_dualFeasible :
    IsSPTDualFeasible table1DecisionMatrix dmuB dmuBSPTPi dmuBSPTQ dmuBSPTP := by
  refine isSPTDualFeasible_iff.mpr ⟨fun i ↦ ?_, fun r ↦ ?_, by simp [dmuBSPTPi, dmuA_def, dmuB_def],
    fun _ ↦ by simp only [dmuBSPTPi]; split_ifs <;> norm_num, fun _ ↦ le_rfl,
    fun _ ↦ by simp only [dmuBSPTP]; split_ifs <;> norm_num⟩
  · rw [sum_erase_dmuB_mul_dmuBSPTPi]
    fin_cases i <;> simp [dmuBSPTQ, dmuA_def, dmuB_def, table1Input_def] <;> norm_num
  · rw [sum_erase_dmuB_mul_dmuBSPTPi]
    fin_cases r <;> simp [dmuBSPTP, dmuA_def, dmuB_def, table1Output_def] <;> norm_num

private lemma dmuBSPT_gap_neg_of_other :
    (sptVirtualGap table1DecisionMatrix dmuBSPTV dmuBSPTU 0 < 0) ∧
      (sptVirtualGap table1DecisionMatrix dmuBSPTV dmuBSPTU 1 = 0) ∧
      (sptVirtualGap table1DecisionMatrix dmuBSPTV dmuBSPTU 3 < 0) ∧
      (sptVirtualGap table1DecisionMatrix dmuBSPTV dmuBSPTU 4 < 0) ∧
      sptVirtualGap table1DecisionMatrix dmuBSPTV dmuBSPTU 5 < 0 := by
  simp only [sptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two, dmuBSPTV, dmuBSPTU,
    table1DecisionMatrix_input, table1DecisionMatrix_output, table1Input_def, table1Output_def]
  norm_num

private lemma dmuBSPT_primalFeasible :
    IsSPTPrimalFeasible table1DecisionMatrix dmuB 1 dmuBSPTV dmuBSPTU := by
  obtain ⟨h0, h1, h3, h4, h5⟩ := dmuBSPT_gap_neg_of_other
  refine isSPTPrimalFeasible_iff.mpr ⟨fun j hj ↦ ?_,
    fun i ↦ by
      fin_cases i
      · simp [dmuBSPTV]
      · simp [dmuBSPTV, dmuB_def, table1Input_def]; norm_num,
    fun r ↦ by fin_cases r <;> simp [dmuBSPTU, dmuB_def, table1Output_def],
    fun _ ↦ by simp only [dmuBSPTV]; split_ifs <;> norm_num⟩
  rw [dmuB_def] at hj; fin_cases j; exacts [h0.le, h1.le, by simp at hj, h3.le, h4.le, h5.le]

private lemma dmuBSPT_val_eq :
    sptVirtualGap table1DecisionMatrix dmuBSPTV dmuBSPTU dmuB = tapObj 1 dmuBSPTQ dmuBSPTP := by
  simp only [sptVirtualGap_def, pvInput_def, pvOutput_def, tapObj_def, Fin.sum_univ_two, dmuBSPTV,
    dmuBSPTU, dmuBSPTQ, dmuBSPTP, table1DecisionMatrix_input, table1DecisionMatrix_output,
    dmuB_def, table1Input_def, table1Output_def]; norm_num

private lemma dmuBSPT_primalOptimal :
    IsSPTPrimalOptimal table1DecisionMatrix dmuB 1 dmuBSPTV dmuBSPTU :=
  spt_primalOptimal_of_eq dmuBSPT_dualFeasible dmuBSPT_primalFeasible dmuBSPT_val_eq

private lemma dmuBSPT_dualOptimal :
    IsSPTDualOptimal table1DecisionMatrix dmuB 1 dmuBSPTPi dmuBSPTQ dmuBSPTP :=
  spt_dualOptimal_of_eq dmuBSPT_dualFeasible dmuBSPT_primalFeasible dmuBSPT_val_eq.symm

/-- Statement-discrepancy witness on `table1DecisionMatrix` at `dmuB`: Step II optimal `(v★, u★)` at
`τ = 1 / 2` violates `IsLiteralSPTPrimalFeasible`, and at `τ = 1` both literal primal programs are
unbounded above. -/
theorem exists_literal_sptPrimal_infeasible_or_unbounded :
    (∃ v u, IsSPTPrimalOptimal table1DecisionMatrix dmuB (1 / 2) v u ∧
      pvOutput table1DecisionMatrix u dmuB = 1 ∧
      ¬ IsLiteralSPTPrimalFeasible table1DecisionMatrix dmuB (1 / 2) v u) ∧
    (∀ M : ℝ, ∃ v u, IsLiteralSPTPrimalFeasible table1DecisionMatrix dmuB 1 v u ∧
      M < sptVirtualGap table1DecisionMatrix v u dmuB) ∧
    ∀ (κ M : ℝ), ∃ v u w, IsLiteralSTScPrimalFeasible table1DecisionMatrix dmuB 1 v u w ∧
      M < stscObj table1DecisionMatrix dmuB κ v u w := by
  let v₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 1 / 29
  let u₀ : Fin 2 → ℝ := fun r ↦ if r = 0 then 1 / 567 else 3 / 89
  have hpvU : pvOutput table1DecisionMatrix dmuBSPTU dmuB = 2 := by
    simp [pvOutput_def, Fin.sum_univ_two, dmuBSPTU]; norm_num
  obtain ⟨hOpt2, hpv2⟩ := spt_stepII_primalOptimal dmuBSPT_primalOptimal (by rw [hpvU]; norm_num)
  rw [sptGoalScale_def, hpvU] at hOpt2 hpv2
  have hgap_neg : ∀ j ∈ Finset.univ.erase dmuB,
      sptVirtualGap table1DecisionMatrix v₀ u₀ j ≤ 0 := by
    intro j hj; rw [dmuB_def] at hj
    have hall : (sptVirtualGap table1DecisionMatrix v₀ u₀ 0 ≤ 0) ∧
        (sptVirtualGap table1DecisionMatrix v₀ u₀ 1 ≤ 0) ∧
        (sptVirtualGap table1DecisionMatrix v₀ u₀ 3 ≤ 0) ∧
        (sptVirtualGap table1DecisionMatrix v₀ u₀ 4 ≤ 0) ∧
        sptVirtualGap table1DecisionMatrix v₀ u₀ 5 ≤ 0 := by
      simp only [sptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two, v₀, u₀,
        table1DecisionMatrix_input, table1DecisionMatrix_output, table1Input_def, table1Output_def]
      norm_num
    fin_cases j; exacts [hall.1, hall.2.1, by simp at hj, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2]
  have hvin : ∀ i, 1 ≤ table1DecisionMatrix.input i dmuB * v₀ i := fun i ↦ by
    fin_cases i <;> simp [v₀, dmuB_def, table1Input_def]
  have hvout : ∀ r, 1 ≤ table1DecisionMatrix.output r dmuB * u₀ r := fun r ↦ by
    fin_cases r
    · simp [u₀, dmuB_def, table1Output_def]
    · simp [u₀, dmuB_def, table1Output_def]; norm_num
  have hv0nn : ∀ i, 0 ≤ v₀ i := fun _ ↦ by simp only [v₀]; split_ifs <;> norm_num
  have hpos_spt : 0 < sptVirtualGap table1DecisionMatrix v₀ u₀ dmuB := by
    simp [sptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two, v₀, u₀]
  refine ⟨⟨(1 / 2 : ℝ) • dmuBSPTV, (1 / 2 : ℝ) • dmuBSPTU, hOpt2, hpv2, fun hlit ↦ ?_⟩,
    literal_sptPrimal_unbounded_of_pos_gap zero_le_one
      (isLiteralSPTPrimalFeasible_iff.mpr ⟨hgap_neg, hvin, hvout, hv0nn⟩) hpos_spt,
    fun κ M ↦ literal_stscPrimal_unbounded_of_pos_obj zero_le_one
      (isLiteralSTScPrimalFeasible_iff.mpr ⟨fun j hj ↦ by
        rw [stscVirtualGap_def, add_zero]; exact hgap_neg j hj, hvin, hvout, hv0nn⟩)
      (by simpa [stscObj_def, sptVirtualGap_def] using hpos_spt) M⟩
  have h0 := (isLiteralSPTPrimalFeasible_iff.mp hlit).2.1 0
  simp [dmuBSPTV] at h0; linarith

private lemma ptDualOptimal_zero_of_ptPrimalFeasible_zero {I R J : Type*} [Fintype I] [Fintype R]
    [Fintype J] [DecidableEq J] {D : DecisionMatrix I R J} {o : J} {v : I → ℝ} {u : R → ℝ}
    (hgap : ∀ j, 0 ≤ ptVirtualGap D v u j) (hgap_o : ptVirtualGap D v u o = 0)
    (hin : ∀ i, 1 ≤ D.input i o * v i) (hout : ∀ r, 1 ≤ D.output r o * u r) :
    IsPTDualOptimal D o 1 (fun j ↦ if j = o then 1 else 0) 0 0 := by
  refine isPTDualOptimal_iff.mpr ⟨isPTDualFeasible_iff.mpr ⟨fun _ ↦ by simp, fun _ ↦ by simp,
    fun _ ↦ by split_ifs <;> norm_num, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩, fun π' Q' P' h' ↦ ?_⟩
  have hsum_in : (∑ j, pvInput D v j * π' j) = pvInput D v o - ∑ i, v i * (Q' i * D.input i o) := by
    simp_rw [pvInput_def, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := h'.input_eq i; rw [← Finset.mul_sum]
    calc v i * ∑ j, D.input i j * π' j = v i * (D.input i o - Q' i * D.input i o) := by
          congr 1; linarith
      _ = v i * D.input i o - v i * (Q' i * D.input i o) := by ring
  have hsum_out : (∑ j, pvOutput D u j * π' j) =
      pvOutput D u o + ∑ r, u r * (P' r * D.output r o) := by
    simp_rw [pvOutput_def, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr := h'.output_eq r; rw [← Finset.mul_sum]
    calc u r * ∑ j, D.output r j * π' j = u r * (D.output r o + P' r * D.output r o) := by
          congr 1; linarith
      _ = u r * D.output r o + u r * (P' r * D.output r o) := by ring
  have hrew : (∑ j, ptVirtualGap D v u j * π' j) = ptVirtualGap D v u o -
      ((∑ i, v i * (Q' i * D.input i o)) + ∑ r, u r * (P' r * D.output r o)) := by
    simp_rw [ptVirtualGap_def, sub_mul, Finset.sum_sub_distrib, hsum_in, hsum_out]; ring
  rw [tapObj_def, tapObj_def]; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ mul_nonneg (hgap j) (h'.pi_nonneg j),
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      show Q' i * 1 ≤ v i * (Q' i * D.input i o) by nlinarith [hin i, h'.q_nonneg i],
    Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦
      show P' r * 1 ≤ u r * (P' r * D.output r o) by nlinarith [hout r, h'.p_nonneg r]]

/-- Statement-discrepancy counterexample for the unguarded `sPT` ratio bound: DMU `0` is
`PT`-efficient and strictly `sPT` super-efficient, yet every `sPT` primal optimal `(v, u)` at any
`0 < τ` has `pvInput = 0` and `ptEfficiency = 0`. -/
theorem exists_spt_zero_pvInput_counterexample :
    ∃ (D : DecisionMatrix (Fin 1) (Fin 2) (Fin 6)) (π₀ : Fin 6 → ℝ) (Q₀ : Fin 1 → ℝ)
      (P₀ : Fin 2 → ℝ) (v₁ : Fin 1 → ℝ) (u₁ : Fin 2 → ℝ),
      (∃ πPT, IsPTDualOptimal D 0 1 πPT 0 0) ∧
      IsSPTDualOptimal D 0 1 π₀ Q₀ P₀ ∧ IsSPTPrimalOptimal D 0 1 v₁ u₁ ∧
      0 < tapObj 1 Q₀ P₀ ∧ 0 < pvOutput D u₁ 0 ∧
      sptVirtualGap D (sptGoalScale D u₁ 0 • v₁) (sptGoalScale D u₁ 0 • u₁) 0 = 1 ∧
      ∀ {τ : ℝ}, 0 < τ → ∀ v u, IsSPTPrimalOptimal D 0 τ v u →
        pvInput D v 0 = 0 ∧ ptEfficiency D v u 0 = 0 := by
  let D : DecisionMatrix (Fin 1) (Fin 2) (Fin 6) :=
    { input := Matrix.of fun _ _ ↦ 1
      output := Matrix.of fun r j ↦ if j = 0 then (if r = 0 then 10 else 1)
        else (if r = 0 then 1 else 10)
      input_pos := fun _ _ ↦ zero_lt_one
      output_pos := fun _ _ ↦ by dsimp only [Matrix.of_apply]; split_ifs <;> norm_num }
  let π₀ : Fin 6 → ℝ := fun j ↦ if j = 1 then 1 / 10 else 0
  let Q₀ : Fin 1 → ℝ := 0; let P₀ : Fin 2 → ℝ := fun r ↦ if r = 0 then 99 / 100 else 0
  let v₁ : Fin 1 → ℝ := 0; let u₁ : Fin 2 → ℝ := fun r ↦ if r = 0 then 1 / 10 else -1 / 100
  have hPT : IsPTDualOptimal D 0 1 (fun j ↦ if j = 0 then 1 else 0) 0 0 :=
    ptDualOptimal_zero_of_ptPrimalFeasible_zero (v := fun _ ↦ 11) (u := fun _ ↦ 1)
      (fun _ ↦ by
        simp only [ptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_one,
          Fin.sum_univ_two, Fin.isValue, D, Matrix.of_apply, ↓reduceIte, one_ne_zero]
        split_ifs <;> norm_num)
      (by simp only [ptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_one,
        Fin.sum_univ_two, Fin.isValue, D, Matrix.of_apply, ↓reduceIte, one_ne_zero]; norm_num)
      (fun _ ↦ by simp [D]) (fun r ↦ by fin_cases r <;> simp [D])
  have hsum_pi0 : ∀ f : Fin 6 → ℝ, (∑ j ∈ Finset.univ.erase 0, f j * π₀ j) = f 1 * (1 / 10) :=
    fun f ↦ by
      rw [Finset.sum_eq_single 1 (fun j _ hj1 ↦ by simp [π₀, hj1])
        (fun h ↦ absurd (by decide : (1 : Fin 6) ∈ Finset.univ.erase 0) h)]; simp [π₀]
  have hDFeas : IsSPTDualFeasible D 0 π₀ Q₀ P₀ := by
    refine isSPTDualFeasible_iff.mpr ⟨fun _ ↦ by rw [hsum_pi0]; simp [D, Q₀]; norm_num,
      fun r ↦ ?_, by simp [π₀], fun _ ↦ by simp only [π₀]; split_ifs <;> norm_num,
      fun _ ↦ le_rfl, fun _ ↦ by simp only [P₀]; split_ifs <;> norm_num⟩
    rw [hsum_pi0]; fin_cases r
    · simp [D, P₀]; norm_num
    · simp [D, P₀]
  have hPFeas : IsSPTPrimalFeasible D 0 1 v₁ u₁ := by
    refine isSPTPrimalFeasible_iff.mpr ⟨fun j hj ↦ ?_, fun _ ↦ by simp [v₁], fun r ↦ ?_,
      fun _ ↦ le_rfl⟩
    · simp only [sptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_one, Fin.sum_univ_two,
        Fin.isValue, v₁, u₁, Pi.zero_apply, zero_mul, neg_zero, zero_add, ↓reduceIte, one_ne_zero,
        D, Matrix.of_apply, (Finset.mem_erase.mp hj).1]; norm_num
    · fin_cases r
      · simp [D, u₁]
      · simp [D, u₁]; norm_num
  have hVal : sptVirtualGap D v₁ u₁ 0 = tapObj 1 Q₀ P₀ := by
    simp only [sptVirtualGap_def, pvInput_def, pvOutput_def, tapObj_def, Fin.sum_univ_one,
      Fin.sum_univ_two, Fin.isValue, v₁, u₁, Q₀, P₀, Pi.zero_apply, zero_mul, neg_zero, zero_add,
      ↓reduceIte, one_ne_zero, D, Matrix.of_apply]; norm_num
  have hDOpt := spt_dualOptimal_of_eq hDFeas hPFeas hVal.symm
  have hpv_pos : 0 < pvOutput D u₁ 0 := by
    simp only [pvOutput_def, Fin.sum_univ_two, Fin.isValue, u₁, ↓reduceIte, one_ne_zero, D,
      Matrix.of_apply]; norm_num
  refine ⟨D, π₀, Q₀, P₀, v₁, u₁, ⟨_, hPT⟩, hDOpt, spt_primalOptimal_of_eq hDFeas hPFeas hVal,
    by rw [← hVal, sptVirtualGap_def, pvInput_def]; simp [v₁, hpv_pos], hpv_pos,
    by rw [sptVirtualGap_smul, sptVirtualGap_def, pvInput_def]; simp [v₁, sptGoalScale_def,
      inv_mul_cancel₀ hpv_pos.ne'],
    fun {τ} hτ v u hvOpt ↦ ?_⟩
  have hcs4 := ((spt_complementary_slackness_iff hDFeas hvOpt.feasible).mp
    (sptVirtualGap_eq_tapObj_of_optimal hvOpt (spt_stepII_dualOptimal hDOpt hτ)).symm).2.2.2 0
  rw [hsum_pi0] at hcs4
  simp only [D, Q₀, Matrix.of_apply, Pi.zero_apply, zero_mul, add_zero, one_mul] at hcs4
  have hpv0 : pvInput D v 0 = 0 := by simp [pvInput_def, show v 0 = 0 by linarith]
  exact ⟨hpv0, by rw [ptEfficiency_def, hpv0, div_zero]⟩

/-- Statement-discrepancy counterexample for unguarded positivity of `superAvInput` on
`DecisionMatrix (Fin 1) (Fin 2) (Fin 6)` at `κ = 1 / 2`: `superAvInput = -71 / 290 < 0` and
`stscEfficiency = -770 / 71 < 0` at the unique optimal solution. -/
theorem exists_stsc_neg_efficiency_counterexample :
    ∃ (D : DecisionMatrix (Fin 1) (Fin 2) (Fin 6)) (π₀ : Fin 6 → ℝ) (Q₀ : Fin 1 → ℝ)
      (P₀ : Fin 2 → ℝ) (v₁ : Fin 1 → ℝ) (u₁ : Fin 2 → ℝ) (w₁ : ℝ),
      let κ : ℝ := 1 / 2
      let γ : ℝ := tapInputShare Q₀ P₀
      (∃ πPT, IsPTDualOptimal D 0 1 πPT 0 0) ∧
      IsSTScDualOptimal D 0 κ 1 π₀ Q₀ P₀ ∧ IsSTScPrimalOptimal D 0 κ 1 v₁ u₁ w₁ ∧
      0 < stscObj D 0 κ v₁ u₁ w₁ ∧ γ = 10 / 29 ∧
      superAvOutput D u₁ γ (κ * w₁) 0 = 77 / 29 ∧
      superAvInput D v₁ γ (κ * w₁) 0 = -71 / 290 ∧
      stscEfficiency D v₁ u₁ γ (κ * w₁) 0 = -770 / 71 ∧
      stscEfficiency D (stscGoalScale D u₁ γ κ w₁ 0 • v₁)
        (stscGoalScale D u₁ γ κ w₁ 0 • u₁) γ
        (κ * (stscGoalScale D u₁ γ κ w₁ 0 * w₁)) 0 < 0 := by
  let D : DecisionMatrix (Fin 1) (Fin 2) (Fin 6) :=
    { input := Matrix.of fun _ j ↦ if j = 0 then 1 else 4
      output := Matrix.of fun _ j ↦ if j = 0 then 10 else 1
      input_pos := fun _ _ ↦ by dsimp only [Matrix.of_apply]; split_ifs <;> norm_num
      output_pos := fun _ _ ↦ by dsimp only [Matrix.of_apply]; split_ifs <;> norm_num }
  let κ : ℝ := 1 / 2; let π₀ : Fin 6 → ℝ := fun j ↦ if j = 1 then 1 / 2 else 0
  let Q₀ : Fin 1 → ℝ := fun _ ↦ 1; let P₀ : Fin 2 → ℝ := fun _ ↦ 19 / 20
  let v₁ : Fin 1 → ℝ := fun _ ↦ 1; let u₁ : Fin 2 → ℝ := fun _ ↦ 1 / 10
  let w₁ : ℝ := 19 / 5; let γ : ℝ := tapInputShare Q₀ P₀
  have hPT : IsPTDualOptimal D 0 1 (fun j ↦ if j = 0 then 1 else 0) 0 0 :=
    ptDualOptimal_zero_of_ptPrimalFeasible_zero (v := fun _ ↦ 2) (u := fun _ ↦ 1 / 10)
      (fun _ ↦ by simp only [ptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_one,
        Fin.sum_univ_two, D, Matrix.of_apply]; split_ifs <;> norm_num)
      (by simp only [ptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_one,
        Fin.sum_univ_two, D, Matrix.of_apply, ↓reduceIte]; norm_num)
      (fun _ ↦ by simp [D]) (fun _ ↦ by simp [D])
  have hsum_pi0_mul : ∀ f : Fin 6 → ℝ, (∑ j ∈ Finset.univ.erase 0, f j * π₀ j) = f 1 * (1 / 2) :=
    fun f ↦ by
      rw [Finset.sum_eq_single 1 (fun j _ hj1 ↦ by simp [π₀, hj1])
        (fun h ↦ absurd (by decide : (1 : Fin 6) ∈ Finset.univ.erase 0) h)]; simp [π₀]
  have hDFeas : IsSTScDualFeasible D 0 κ π₀ Q₀ P₀ :=
    isSTScDualFeasible_iff.mpr ⟨isSPTDualFeasible_iff.mpr ⟨fun _ ↦ by
      rw [hsum_pi0_mul]; simp [D, Q₀]; norm_num, fun _ ↦ by
      rw [hsum_pi0_mul]; simp [D, P₀]; norm_num, by simp [π₀], fun _ ↦ by
      simp only [π₀]; split_ifs <;> norm_num, fun _ ↦ by norm_num [Q₀],
      fun _ ↦ by norm_num [P₀]⟩, by simpa [κ] using hsum_pi0_mul (fun _ ↦ 1)⟩
  have hPFeas : IsSTScPrimalFeasible D 0 1 v₁ u₁ w₁ :=
    isSTScPrimalFeasible_iff.mpr ⟨fun j hj ↦ by
      simp only [stscVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_one, Fin.sum_univ_two,
        D, Matrix.of_apply, (Finset.mem_erase.mp hj).1, ↓reduceIte, v₁, u₁, w₁]; norm_num,
      fun _ ↦ by simp [D, v₁], fun _ ↦ by simp [D, u₁], fun _ ↦ by norm_num [v₁]⟩
  have hVal : stscObj D 0 κ v₁ u₁ w₁ = tapObj 1 Q₀ P₀ := by
    simp only [stscObj_def, tapObj_def, pvInput_def, pvOutput_def, Fin.sum_univ_one,
      Fin.sum_univ_two, D, Matrix.of_apply, ↓reduceIte, v₁, u₁, w₁, κ, Q₀, P₀]; norm_num
  have hγ : γ = 10 / 29 := by
    dsimp only [γ]; rw [tapInputShare_def]; simp only [Fin.sum_univ_one, Fin.sum_univ_two, Q₀, P₀]
    norm_num
  have havOut : superAvOutput D u₁ γ (κ * w₁) 0 = 77 / 29 := by
    rw [superAvOutput_def, pvOutput_def, Fin.sum_univ_two, hγ]
    simp only [D, Matrix.of_apply, ↓reduceIte, u₁, κ, w₁]; norm_num
  have havIn : superAvInput D v₁ γ (κ * w₁) 0 = -71 / 290 := by
    rw [superAvInput_def, pvInput_def, Fin.sum_univ_one, hγ]
    simp only [D, Matrix.of_apply, ↓reduceIte, v₁, κ, w₁]; norm_num
  have heff : stscEfficiency D v₁ u₁ γ (κ * w₁) 0 = -770 / 71 := by
    rw [stscEfficiency_def, havOut, havIn]; norm_num
  have hpv_pos : 0 < superAvOutput D u₁ γ (κ * w₁) 0 := by rw [havOut]; norm_num
  exact ⟨D, π₀, Q₀, P₀, v₁, u₁, w₁, ⟨_, hPT⟩, stsc_dualOptimal_of_eq hDFeas hPFeas hVal.symm,
    stsc_primalOptimal_of_eq hDFeas hPFeas hVal,
    by rw [hVal]; simp only [tapObj_def, Fin.sum_univ_one, Fin.sum_univ_two, Q₀, P₀]; norm_num,
    hγ, havOut, havIn, heff, by
      rw [stscEfficiency_def, show κ * (stscGoalScale D u₁ γ κ w₁ 0 * w₁) =
          stscGoalScale D u₁ γ κ w₁ 0 * (κ * w₁) by ring, superAvOutput_smul, superAvInput_smul,
        mul_div_mul_left _ _ (by rw [stscGoalScale_def]; exact (one_div_pos.mpr hpv_pos).ne'),
        ← stscEfficiency_def, heff]; norm_num⟩

/-- Statement-discrepancy counterexample for Step II `sPT` output scaling when `tapObj = 0`: on a
strictly positive `DecisionMatrix (Fin 2) (Fin 1) (Fin 6)` (`n = 6 = 2(m + s)`) with pairwise
distinct columns, DMU `0` is `PT`-efficient yet ray-collinear with DMU `1`, so `tapObj 1 0 0 = 0`
and `(v, u) = (0, 0)` is Step I `sPT` primal optimal with `pvOutput D 0 0 = 0`. -/
theorem exists_spt_zero_pvOutput_counterexample :
    ∃ (D : DecisionMatrix (Fin 2) (Fin 1) (Fin 6)) (π₀ : Fin 6 → ℝ),
      (∀ j₁ j₂ : Fin 6, j₁ ≠ j₂ → D.input 0 j₁ ≠ D.input 0 j₂) ∧
      (∃ πPT, IsPTDualOptimal D 0 1 πPT 0 0) ∧
      IsSPTDualOptimal D 0 1 π₀ 0 0 ∧
      IsSPTPrimalOptimal D 0 1 0 0 ∧
      pvOutput D 0 0 = 0 ∧ sptGoalScale D 0 0 = 0 := by
  let D : DecisionMatrix (Fin 2) (Fin 1) (Fin 6) :=
    { input := Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 4 | 0, 4 => 5 | 0, 5 => 6
        | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 4 | 1, 3 => 3 | 1, 4 => 6 | 1, 5 => 5
      output := Matrix.of fun _ j ↦ if j = 1 then 2 else 1
      input_pos := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]
      output_pos := fun _ j ↦ by dsimp only [Matrix.of_apply]; split_ifs <;> norm_num }
  let π₀ : Fin 6 → ℝ := fun j ↦ if j = 1 then 1 / 2 else 0
  have hDist : ∀ j₁ j₂ : Fin 6, j₁ ≠ j₂ → D.input 0 j₁ ≠ D.input 0 j₂ := by
    intro j₁ j₂ hne
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all [D]
  have hPT : IsPTDualOptimal D 0 1 (fun j ↦ if j = 0 then 1 else 0) 0 0 :=
    ptDualOptimal_zero_of_ptPrimalFeasible_zero (v := fun _ ↦ 1) (u := fun _ ↦ 2)
      (fun j ↦ by
        fin_cases j <;> simp [ptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two,
          D] <;> norm_num)
      (by simp [ptVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_two,
        D]; norm_num)
      (fun i ↦ by fin_cases i <;> simp [D]) (fun r ↦ by fin_cases r; simp [D])
  have hsum_pi0 : ∀ f : Fin 6 → ℝ, (∑ j ∈ Finset.univ.erase 0, f j * π₀ j) = f 1 * (1 / 2) :=
    fun f ↦ by
      rw [Finset.sum_eq_single 1 (fun j _ hj1 ↦ by simp [π₀, hj1])
        (fun h ↦ absurd (by decide : (1 : Fin 6) ∈ Finset.univ.erase 0) h)]; simp [π₀]
  have hDFeas : IsSPTDualFeasible D 0 π₀ 0 0 := isSPTDualFeasible_iff.mpr
    ⟨fun i ↦ by rw [hsum_pi0]; fin_cases i <;> simp [D],
      fun r ↦ by rw [hsum_pi0]; fin_cases r; simp [D],
      by simp [π₀], fun _ ↦ by simp only [π₀]; split_ifs <;> norm_num,
      fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hPFeas : IsSPTPrimalFeasible D 0 1 0 0 := sptPrimal_zero_feasible D 0 zero_le_one
  have hVal : sptVirtualGap D 0 0 0 = tapObj 1 (0 : Fin 2 → ℝ) (0 : Fin 1 → ℝ) := by
    simp [sptVirtualGap_def, pvInput_def, pvOutput_def, tapObj_def]
  exact ⟨D, π₀, hDist, ⟨_, hPT⟩, spt_dualOptimal_of_eq hDFeas hPFeas hVal.symm,
    spt_primalOptimal_of_eq hDFeas hPFeas hVal,
    by simp [pvOutput_def], by simp [sptGoalScale_def, pvOutput_def]⟩

end Counterexamples

/-! ### 2. Benchmarks & Adjusted Super-Efficiency = 1 (`sPT` and `sTSc`) -/

section BenchmarksPositivity
variable {I R J : Type*} [Fintype J] [DecidableEq J]

/-- For every `sPT` dual feasible `(π, Q, P)`, `peerSumInput D π i ≤ sptBenchmarkInput D o Q i`. -/
theorem spt_peerSumInput_le_benchmark {D : DecisionMatrix I R J} {o : J} {π : J → ℝ}
    {Q : I → ℝ} {P : R → ℝ} (hD : IsSPTDualFeasible D o π Q P) (i : I) :
    peerSumInput D π i ≤ sptBenchmarkInput D o Q i := by
  rw [peerSumInput_eq_sum_erase hD.pi_self, sptBenchmarkInput_def]
  linarith [hD.input_le i, mul_add (D.input i o) 1 (Q i)]

/-- Every `sPT` dual feasible `(π, Q, P)` satisfies `peerSumOutput = sptBenchmarkOutput`. -/
theorem spt_peerSumOutput_eq_benchmark {D : DecisionMatrix I R J} {o : J} {π : J → ℝ}
    {Q : I → ℝ} {P : R → ℝ} (hD : IsSPTDualFeasible D o π Q P) (r : R) :
    peerSumOutput D π r = sptBenchmarkOutput D o P r := by
  rw [peerSumOutput_eq_sum_erase hD.pi_self, sptBenchmarkOutput_def]
  linarith [hD.output_eq r, mul_sub (D.output r o) 1 (P r)]

/-- For any `sPT` dual feasible `(π, Q, P)`, `firstSICScalar π = ∑ j ∈ Finset.univ.erase o, π j`. -/
theorem firstSICScalar_eq_sum_erase_of_isSPTDualFeasible {D : DecisionMatrix I R J} {o : J}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} (hD : IsSPTDualFeasible D o π Q P) :
    firstSICScalar π = ∑ j ∈ Finset.univ.erase o, π j := by
  rw [firstSICScalar_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ o), hD.pi_self, zero_add]

/-- Every coordinate of `sptBenchmarkInput D o Q i` is strictly positive for `sTSc` dual feasible
`(π, Q, P)`. -/
theorem sptBenchmarkInput_pos_of_isSTScDualFeasible {D : DecisionMatrix I R J} {o : J}
    {κ : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} (hD : IsSTScDualFeasible D o κ π Q P) (i : I) :
    0 < sptBenchmarkInput D o Q i := by
  rw [sptBenchmarkInput_def]
  exact mul_pos (D.input_pos i o) (by linarith [hD.sptFeasible.q_nonneg i])

private lemma exists_pos_pi_erase_of_isSTScDualFeasible {D : DecisionMatrix I R J} {o : J}
    {κ : ℝ} (hκ : 0 < κ) {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hD : IsSTScDualFeasible D o κ π Q P) : ∃ j ∈ Finset.univ.erase o, 0 < π j := by
  by_contra! hle; linarith [hD.sum_erase_pi_eq, Finset.sum_nonpos fun j hj ↦ hle j hj]

/-- Every coordinate of `sptBenchmarkOutput D o P r` is strictly positive when `0 < κ`. -/
theorem sptBenchmarkOutput_pos_of_isSTScDualFeasible {D : DecisionMatrix I R J} {o : J}
    {κ : ℝ} (hκ : 0 < κ) {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hD : IsSTScDualFeasible D o κ π Q P) (r : R) : 0 < sptBenchmarkOutput D o P r := by
  obtain ⟨j₁, hj₁, hj₁pos⟩ := exists_pos_pi_erase_of_isSTScDualFeasible hκ hD
  have hpos_sum : 0 < ∑ j ∈ Finset.univ.erase o, D.output r j * π j :=
    (mul_pos (D.output_pos r j₁) hj₁pos).trans_le (Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (D.output_nonneg r j) (hD.sptFeasible.pi_nonneg j)) hj₁)
  have h1P : 0 < (1 - P r) * D.output r o := by
    linarith [hD.sptFeasible.output_eq r, sub_mul 1 (P r) (D.output r o)]
  rw [sptBenchmarkOutput_def]
  exact mul_pos (D.output_pos r o) (pos_of_mul_pos_left h1P (D.output_nonneg r o))

/-- Every coordinate of `peerSumInput D π i` is strictly positive when `0 < κ`. -/
theorem peerSumInput_pos_of_isSTScDualFeasible {D : DecisionMatrix I R J} {o : J}
    {κ : ℝ} (hκ : 0 < κ) {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hD : IsSTScDualFeasible D o κ π Q P) (i : I) : 0 < peerSumInput D π i := by
  obtain ⟨j₁, hj₁, hj₁pos⟩ := exists_pos_pi_erase_of_isSTScDualFeasible hκ hD
  rw [peerSumInput_eq_sum_erase hD.sptFeasible.pi_self]
  exact (mul_pos (D.input_pos i j₁) hj₁pos).trans_le (Finset.single_le_sum
    (fun j _ ↦ mul_nonneg (D.input_nonneg i j) (hD.sptFeasible.pi_nonneg j)) hj₁)

/-- Every coordinate of `peerSumOutput D π r` is strictly positive when `0 < κ`. -/
theorem peerSumOutput_pos_of_isSTScDualFeasible {D : DecisionMatrix I R J} {o : J}
    {κ : ℝ} (hκ : 0 < κ) {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hD : IsSTScDualFeasible D o κ π Q P) (r : R) : 0 < peerSumOutput D π r := by
  rw [spt_peerSumOutput_eq_benchmark hD.sptFeasible r]
  exact sptBenchmarkOutput_pos_of_isSTScDualFeasible hκ hD r

end BenchmarksPositivity

/-- Statement-discrepancy counterexample for Step II `sTSc` scaling and adjusted unit
super-efficiency: on a strictly positive `DecisionMatrix (Fin 1) (Fin 2) (Fin 6)` (`n = 6 = 2(m+s)`)
with pairwise distinct columns, DMU `0` is `PT`-efficient and has `stscObj = 4 / 5 > 0` at `κ = 2`,
yet:
1. Step I `sTSc` primal optimal `(vA, uA, wA)` has `superAvOutput = -19 < 0` and
   `stscGoalScale = -1 / 19 < 0`.
2. Step I `sTSc` primal optimal `(vB, uB, 0)` has `superAvOutput = 4 / 5 > 0`, while on the
   benchmark-adjusted matrix `D'` (where `peerSum` and `sptBenchmark` coincide), `(vB, uB, 0)` is
   `sTSc` primal optimal with `superAvOutput D' (c • uB) γ' (κ * (c * 0)) 0 = 0` and
   `stscEfficiency = 0 ≠ 1` for every `c` and `γ'`. -/
theorem exists_stsc_superAvOutput_counterexample :
    ∃ (D : DecisionMatrix (Fin 1) (Fin 2) (Fin 6)) (π₀ : Fin 6 → ℝ) (Q₀ : Fin 1 → ℝ)
      (P₀ : Fin 2 → ℝ) (vA vB : Fin 1 → ℝ) (uA uB : Fin 2 → ℝ) (wA : ℝ),
      let κ : ℝ := 2
      let γ : ℝ := tapInputShare Q₀ P₀
      (∀ j₁ j₂ : Fin 6, j₁ ≠ j₂ → D.input 0 j₁ ≠ D.input 0 j₂) ∧
      (∃ πPT, IsPTDualOptimal D 0 1 πPT 0 0) ∧
      IsSTScDualOptimal D 0 κ 1 π₀ Q₀ P₀ ∧
      IsSTScPrimalOptimal D 0 κ 1 vA uA wA ∧
      IsSTScPrimalOptimal D 0 κ 1 vB uB 0 ∧
      stscObj D 0 κ vA uA wA = 4 / 5 ∧
      superAvOutput D uA γ (κ * wA) 0 = -19 ∧
      stscGoalScale D uA γ κ wA 0 = -1 / 19 ∧
      0 < superAvOutput D uB γ (κ * 0) 0 ∧
      peerSumInput D π₀ = sptBenchmarkInput D 0 Q₀ ∧
      peerSumOutput D π₀ = sptBenchmarkOutput D 0 P₀ ∧
      ∀ (hD : IsSTScDualFeasible D 0 κ π₀ Q₀ P₀),
        let D' := D.replaceDMU 0 (sptBenchmarkInput D 0 Q₀) (sptBenchmarkOutput D 0 P₀)
          (sptBenchmarkInput_pos_of_isSTScDualFeasible hD)
          (sptBenchmarkOutput_pos_of_isSTScDualFeasible (by norm_num) hD)
        IsSTScPrimalOptimal D' 0 κ 1 vB uB 0 ∧
          ∀ (c γ' : ℝ),
            superAvOutput D' (c • uB) γ' (κ * (c * 0)) 0 = 0 ∧
            stscEfficiency D' (c • vB) (c • uB) γ' (κ * (c * 0)) 0 = 0 := by
  let D : DecisionMatrix (Fin 1) (Fin 2) (Fin 6) :=
    { input := Matrix.of fun _ j ↦ match j with
        | 0 => 2 | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7
      output := Matrix.of fun r j ↦
        if j = 0 then (if r = 0 then 10 else 20) else (if r = 0 then 1 else 10)
      input_pos := fun _ j ↦ by fin_cases j <;> simp [Matrix.of_apply]
      output_pos := fun _ _ ↦ by dsimp only [Matrix.of_apply]; split_ifs <;> norm_num }
  let κ : ℝ := 2
  let π₀ : Fin 6 → ℝ := fun j ↦ if j = 1 then 2 else 0
  let Q₀ : Fin 1 → ℝ := 0
  let P₀ : Fin 2 → ℝ := fun r ↦ if r = 0 then 4 / 5 else 0
  let vA : Fin 1 → ℝ := 0
  let uA : Fin 2 → ℝ := fun r ↦ if r = 0 then 1 / 10 else -1
  let wA : ℝ := 99 / 10
  let vB : Fin 1 → ℝ := 0
  let uB : Fin 2 → ℝ := fun r ↦ if r = 0 then 1 / 10 else -1 / 100
  let γ : ℝ := tapInputShare Q₀ P₀
  have hDist : ∀ j₁ j₂ : Fin 6, j₁ ≠ j₂ → D.input 0 j₁ ≠ D.input 0 j₂ := by
    intro j₁ j₂ hne
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all [D]
  have hPT : IsPTDualOptimal D 0 1 (fun j ↦ if j = 0 then 1 else 0) 0 0 :=
    ptDualOptimal_zero_of_ptPrimalFeasible_zero
      (v := fun _ ↦ 10) (u := fun r ↦ if r = 0 then 3 / 2 else 1 / 4)
      (fun j ↦ by
        fin_cases j <;> simp [ptVirtualGap_def, pvInput_def, pvOutput_def,
          Fin.sum_univ_two, D] <;> norm_num)
      (by simp [ptVirtualGap_def, pvInput_def, pvOutput_def,
        Fin.sum_univ_two, D]; norm_num)
      (fun _ ↦ by simp [D]; norm_num) (fun r ↦ by fin_cases r <;> simp [D] <;> norm_num)
  have hsum_pi0 : ∀ f : Fin 6 → ℝ, (∑ j ∈ Finset.univ.erase 0, f j * π₀ j) = f 1 * 2 :=
    fun f ↦ by
      rw [Finset.sum_eq_single 1 (fun j _ hj1 ↦ by simp [π₀, hj1])
        (fun h ↦ absurd (by decide : (1 : Fin 6) ∈ Finset.univ.erase 0) h)]; simp [π₀]
  have hDFeas : IsSTScDualFeasible D 0 κ π₀ Q₀ P₀ :=
    isSTScDualFeasible_iff.mpr ⟨isSPTDualFeasible_iff.mpr
      ⟨fun _ ↦ by rw [hsum_pi0]; simp [D, Q₀],
       fun r ↦ by rw [hsum_pi0]; fin_cases r <;> simp [D, P₀] <;> norm_num,
       by simp [π₀], fun _ ↦ by simp only [π₀]; split_ifs <;> norm_num,
       fun _ ↦ le_rfl, fun r ↦ by fin_cases r <;> simp [P₀]; norm_num⟩,
      by simpa [κ] using hsum_pi0 (fun _ ↦ 1)⟩
  have hPA : IsSTScPrimalFeasible D 0 1 vA uA wA :=
    isSTScPrimalFeasible_iff.mpr
      ⟨fun j hj ↦ by
        simp only [stscVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_one,
          Fin.sum_univ_two, D, Matrix.of_apply, (Finset.mem_erase.mp hj).1, ↓reduceIte,
          vA, uA, wA, Fin.isValue, one_ne_zero]; norm_num,
       fun _ ↦ by simp [D, vA],
       fun r ↦ by fin_cases r <;> simp [D, uA]; norm_num,
       fun _ ↦ le_rfl⟩
  have hPB : IsSTScPrimalFeasible D 0 1 vB uB 0 :=
    isSTScPrimalFeasible_iff.mpr
      ⟨fun j hj ↦ by
        simp only [stscVirtualGap_def, pvInput_def, pvOutput_def, Fin.sum_univ_one,
          Fin.sum_univ_two, D, Matrix.of_apply, (Finset.mem_erase.mp hj).1, ↓reduceIte,
          vB, uB, Fin.isValue, one_ne_zero]; norm_num,
       fun _ ↦ by simp [D, vB],
       fun r ↦ by fin_cases r <;> simp [D, uB]; norm_num,
       fun _ ↦ le_rfl⟩
  have hTap : tapObj 1 Q₀ P₀ = 4 / 5 := by
    rw [tapObj_def, Fin.sum_univ_one, Fin.sum_univ_two]
    simp [Q₀, P₀]
  have hObjA : stscObj D 0 κ vA uA wA = 4 / 5 := by
    simp [stscObj_def, pvInput_def, pvOutput_def, Fin.sum_univ_two, D, vA, uA, wA, κ]; norm_num
  have hObjB : stscObj D 0 κ vB uB 0 = 4 / 5 := by
    simp [stscObj_def, pvInput_def, pvOutput_def, Fin.sum_univ_two, D, vB, uB, κ]; norm_num
  have hγ : γ = 0 := by
    dsimp only [γ]; rw [tapInputShare_def, Fin.sum_univ_one, Fin.sum_univ_two]
    simp [Q₀, P₀]
  have havOutA : superAvOutput D uA γ (κ * wA) 0 = -19 := by
    rw [superAvOutput_def, hγ, pvOutput_def, Fin.sum_univ_two]
    simp [D, uA]; norm_num
  have hScaleA : stscGoalScale D uA γ κ wA 0 = -1 / 19 := by
    rw [stscGoalScale_def, havOutA]; norm_num
  have havOutB : 0 < superAvOutput D uB γ (κ * 0) 0 := by
    rw [superAvOutput_def, hγ, pvOutput_def, Fin.sum_univ_two]
    simp [D, uB]; norm_num
  have hPeerIn : peerSumInput D π₀ = sptBenchmarkInput D 0 Q₀ := by
    ext i; fin_cases i
    rw [peerSumInput_eq_sum_erase hDFeas.sptFeasible.pi_self, hsum_pi0, sptBenchmarkInput_def]
    simp [D, Q₀]
  have hPeerOut : peerSumOutput D π₀ = sptBenchmarkOutput D 0 P₀ :=
    funext (spt_peerSumOutput_eq_benchmark hDFeas.sptFeasible)
  refine ⟨D, π₀, Q₀, P₀, vA, vB, uA, uB, wA, hDist, ⟨_, hPT⟩,
    stsc_dualOptimal_of_eq hDFeas hPA (hTap.trans hObjA.symm),
    stsc_primalOptimal_of_eq hDFeas hPA (hObjA.trans hTap.symm),
    stsc_primalOptimal_of_eq hDFeas hPB (hObjB.trans hTap.symm),
    hObjA, havOutA, hScaleA, havOutB, hPeerIn, hPeerOut, fun hD ↦ ?_⟩
  set hx' := sptBenchmarkInput_pos_of_isSTScDualFeasible hD
  set hy' := sptBenchmarkOutput_pos_of_isSTScDualFeasible (by norm_num : (0 : ℝ) < κ) hD
  set D' := D.replaceDMU 0 (sptBenchmarkInput D 0 Q₀) (sptBenchmarkOutput D 0 P₀) hx' hy'
  have hD'Feas : IsSTScDualFeasible D' 0 κ π₀ 0 0 :=
    isSTScDualFeasible_iff.mpr ⟨isSPTDualFeasible_iff.mpr
      ⟨fun i ↦ by
        have hs : (∑ j ∈ Finset.univ.erase 0, D'.input i j * π₀ j) = peerSumInput D π₀ i := by
          rw [peerSumInput_eq_sum_erase hDFeas.sptFeasible.pi_self]
          exact Finset.sum_congr rfl fun j hj ↦ by
            rw [DecisionMatrix.replaceDMU_input_ne _ _ _ _ _ _ _ (Finset.mem_erase.mp hj).1]
        rw [hs, DecisionMatrix.replaceDMU_input_self, hPeerIn]; simp,
       fun r ↦ by
        have hs : (∑ j ∈ Finset.univ.erase 0, D'.output r j * π₀ j) = peerSumOutput D π₀ r := by
          rw [peerSumOutput_eq_sum_erase hDFeas.sptFeasible.pi_self]
          exact Finset.sum_congr rfl fun j hj ↦ by
            rw [DecisionMatrix.replaceDMU_output_ne _ _ _ _ _ _ _ (Finset.mem_erase.mp hj).1]
        rw [hs, DecisionMatrix.replaceDMU_output_self, hPeerOut]; simp,
       by simp [π₀], fun _ ↦ by simp only [π₀]; split_ifs <;> norm_num,
       fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩, hDFeas.sum_erase_pi_eq⟩
  have hPB' : IsSTScPrimalFeasible D' 0 1 vB uB 0 :=
    isSTScPrimalFeasible_iff.mpr
      ⟨fun j hj ↦ by
        have hjo := (Finset.mem_erase.mp hj).1
        have hIn0 : pvInput D' vB j = pvInput D vB j := by simp [pvInput_def, vB]
        have hOutEq : pvOutput D' uB j = pvOutput D uB j := by
          rw [pvOutput_def, pvOutput_def]
          exact Finset.sum_congr rfl fun r _ ↦ by
            rw [DecisionMatrix.replaceDMU_output_ne _ _ _ _ _ _ _ hjo]
        have hEqGap : stscVirtualGap D' vB uB 0 j = stscVirtualGap D vB uB 0 j := by
          rw [stscVirtualGap_def, stscVirtualGap_def, hIn0, hOutEq]
        rw [hEqGap]; exact hPB.gap_le_zero hjo,
       fun i ↦ by rw [DecisionMatrix.replaceDMU_input_self]; simp [vB],
       fun r ↦ by
        rw [DecisionMatrix.replaceDMU_output_self, sptBenchmarkOutput_def]
        fin_cases r <;> simp [D, P₀, uB] <;> norm_num,
       fun _ ↦ le_rfl⟩
  have hpvOutD' : pvOutput D' uB 0 = 0 := by
    rw [pvOutput_def, Fin.sum_univ_two, DecisionMatrix.replaceDMU_output_self,
      DecisionMatrix.replaceDMU_output_self, sptBenchmarkOutput_def, sptBenchmarkOutput_def]
    simp [D, P₀, uB]; norm_num
  have hpvInD' : pvInput D' vB 0 = 0 := by simp [pvInput_def, vB]
  have hObjB' : stscObj D' 0 κ vB uB 0 = tapObj 1 (0 : Fin 1 → ℝ) (0 : Fin 2 → ℝ) := by
    rw [stscObj_def, hpvInD', hpvOutD']; simp [tapObj_def]
  refine ⟨stsc_primalOptimal_of_eq hD'Feas hPB' hObjB', fun c γ' ↦ ?_⟩
  have hOut0 : superAvOutput D' (c • uB) γ' (κ * (c * 0)) 0 = 0 := by
    rw [superAvOutput_def, pvOutput_smul, hpvOutD']; ring
  exact ⟨hOut0, by rw [stscEfficiency_def, hOut0, zero_div]⟩

section AdjustedEfficiency

section
variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J] [DecidableEq J]

/-- At any optimal `sPT` primal–dual pair, `0 < v i` forces `peerSumInput = sptBenchmarkInput`. -/
theorem spt_peerSumInput_eq_benchmark_of_pos_v {D : DecisionMatrix I R J} {o : J} {τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsSPTPrimalOptimal D o τ v u) (hD : IsSPTDualOptimal D o τ π Q P)
    {i : I} (hvi : 0 < v i) : peerSumInput D π i = sptBenchmarkInput D o Q i := by
  have hcs4 := ((spt_complementary_slackness_iff hD.feasible hP.feasible).mp
    (sptVirtualGap_eq_tapObj_of_optimal hP hD).symm).2.2.2 i
  rw [peerSumInput_eq_sum_erase hD.feasible.pi_self, sptBenchmarkInput_def]
  linarith [(mul_eq_zero.mp hcs4).resolve_left hvi.ne', mul_add (D.input i o) 1 (Q i)]

/-- At any optimal `sTSc` primal–dual pair, `0 < v i` forces `peerSumInput = sptBenchmarkInput`. -/
theorem stsc_peerSumInput_eq_benchmark_of_pos_v {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsSTScPrimalOptimal D o κ τ v u w) (hD : IsSTScDualOptimal D o κ τ π Q P)
    {i : I} (hvi : 0 < v i) : peerSumInput D π i = sptBenchmarkInput D o Q i := by
  have hcs4 := ((stsc_complementary_slackness_iff hD.feasible hP.feasible).mp
    (stscObj_eq_tapObj_of_optimal hP hD).symm).2.2.2 i
  rw [peerSumInput_eq_sum_erase hD.feasible.sptFeasible.pi_self, sptBenchmarkInput_def]
  linarith [(mul_eq_zero.mp hcs4).resolve_left hvi.ne', mul_add (D.input i o) 1 (Q i)]

/-- Whenever `[Nonempty R]`, `∃ j, j ≠ o`, and `0 < τ`, every `sPT` dual optimal `(π, Q, P)`
activates at least one peer `j ≠ o` (`0 < π j`), hence has `0 < firstSICScalar π` and `P r < 1`. -/
theorem exists_pos_pi_of_isSPTDualOptimal [Nonempty R] {D : DecisionMatrix I R J} {o : J}
    {τ : ℝ} (hτ : 0 < τ) (hpeer : ∃ j, j ≠ o) {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hD : IsSPTDualOptimal D o τ π Q P) :
    (∃ j ≠ o, 0 < π j) ∧ 0 < firstSICScalar π ∧ ∀ r, P r < 1 := by
  classical
  have hex : ∃ j ≠ o, 0 < π j := by
    by_contra! hno
    have hP1 : ∀ r, P r = 1 := fun r ↦ by
      have hr := hD.feasible.output_eq r
      have h0 : (∑ j ∈ Finset.univ.erase o, D.output r j * π j) = 0 := Finset.sum_eq_zero fun j hj ↦
        by rw [le_antisymm (hno j (Finset.mem_erase.mp hj).1) (hD.feasible.pi_nonneg j), mul_zero]
      rw [h0, zero_add] at hr
      exact mul_right_cancel₀ (D.output_ne_zero r o) (hr.trans (one_mul _).symm)
    obtain ⟨j₁, hj₁⟩ := hpeer
    let S : Finset ℝ := insert 1
      (Finset.univ.image (fun i ↦ D.input i o / D.input i j₁) ∪
        Finset.univ.image (fun r ↦ D.output r o / D.output r j₁))
    let s : ℝ := S.min' (Finset.insert_nonempty _ _)
    have hs_pos : 0 < s := by
      rw [Finset.lt_min'_iff]; intro y hy
      simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hy
      rcases hy with rfl | ⟨i, rfl⟩ | ⟨r, rfl⟩
      · exact zero_lt_one
      · exact div_pos (D.input_pos i o) (D.input_pos i j₁)
      · exact div_pos (D.output_pos r o) (D.output_pos r j₁)
    have hs_in : ∀ i, D.input i j₁ * s ≤ D.input i o := fun i ↦ by
      have hle := Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      linarith [(le_div_iff₀ (D.input_pos i j₁)).mp hle, mul_comm s (D.input i j₁)]
    have hs_out : ∀ r, D.output r j₁ * s ≤ D.output r o := fun r ↦ by
      have hle := Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ r))))
      linarith [(le_div_iff₀ (D.output_pos r j₁)).mp hle, mul_comm s (D.output r j₁)]
    let π' : J → ℝ := fun j ↦ if j = j₁ then s else 0
    let P' : R → ℝ := fun r ↦ 1 - D.output r j₁ * s / D.output r o
    have hsum_pi' : ∀ f : J → ℝ, (∑ j ∈ Finset.univ.erase o, f j * π' j) = f j₁ * s := fun f ↦ by
      rw [Finset.sum_eq_single j₁ (fun j _ hjj₁ ↦ by simp [π', hjj₁])
        (fun h ↦ absurd (Finset.mem_erase.mpr ⟨hj₁, Finset.mem_univ j₁⟩) h)]; simp [π']
    have hFeas' : IsSPTDualFeasible D o π' 0 P' := isSPTDualFeasible_iff.mpr
      ⟨fun i ↦ by rw [hsum_pi']; simp only [Pi.zero_apply, zero_mul, add_zero]; linarith [hs_in i],
        fun r ↦ by rw [hsum_pi']; simp only [P']; rw [sub_mul, one_mul,
          div_mul_cancel₀ _ (D.output_ne_zero r o)]; ring,
        by simp [π', hj₁.symm], fun _ ↦ by simp only [π']; split_ifs; exacts [hs_pos.le, le_rfl],
        fun _ ↦ le_rfl, fun r ↦ sub_nonneg.mpr ((div_le_one (D.output_pos r o)).mpr (hs_out r))⟩
    have hle := hD.tapObj_le hFeas'; rw [tapObj_eq_mul_sum, tapObj_eq_mul_sum] at hle
    have hsum_lt : (∑ _ : I, (0 : ℝ)) + (∑ r : R, P' r) < (∑ i : I, Q i) + ∑ r : R, P r := by
      have hQsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hD.feasible.q_nonneg i
      have hPsum : (∑ r : R, P r) = ∑ _ : R, (1 : ℝ) := Finset.sum_congr rfl fun r _ ↦ hP1 r
      have hP'sum : (∑ r : R, P' r) =
          (∑ _ : R, (1 : ℝ)) - ∑ r : R, D.output r j₁ * s / D.output r o := by
        simp only [P', Finset.sum_sub_distrib]
      have hpos_drop : 0 < ∑ r : R, D.output r j₁ * s / D.output r o :=
        Finset.sum_pos (fun r _ ↦ div_pos (mul_pos (D.output_pos r j₁) hs_pos) (D.output_pos r o))
          Finset.univ_nonempty
      have h0sum : (∑ _ : I, (0 : ℝ)) = 0 := by simp
      linarith
    have hmul_lt := mul_lt_mul_of_pos_left hsum_lt hτ
    rw [show (fun _ : I ↦ (0 : ℝ)) = 0 from rfl] at hmul_lt
    exact absurd (hle.trans_lt hmul_lt) (lt_irrefl _)
  obtain ⟨j₁, hj₁o, hj₁pos⟩ := hex
  refine ⟨⟨j₁, hj₁o, hj₁pos⟩, hj₁pos.trans_le ?_, fun r ↦ ?_⟩
  · rw [firstSICScalar_def]
    exact Finset.single_le_sum (fun j _ ↦ hD.feasible.pi_nonneg j) (Finset.mem_univ j₁)
  · have hpos_sum : 0 < ∑ j ∈ Finset.univ.erase o, D.output r j * π j :=
      (mul_pos (D.output_pos r j₁) hj₁pos).trans_le
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (D.output_nonneg r j) (hD.feasible.pi_nonneg j))
          (Finset.mem_erase.mpr ⟨hj₁o, Finset.mem_univ j₁⟩))
    have h1P : 0 < (1 - P r) * D.output r o := by
      linarith [hD.feasible.output_eq r, sub_mul 1 (P r) (D.output r o)]
    linarith [pos_of_mul_pos_left h1P (D.output_nonneg r o)]

/-- Statement-discrepancy witness on `table1DecisionMatrix` at `dmuB`: every Step I (`τ = 1`)
optimal `sPT` dual solution `(π, Q, P)` at `dmuB` has `peerSumInput < sptBenchmarkInput` at `0`. -/
theorem exists_spt_benchmark_ne_peerSum :
    (∃ π Q P, IsSPTDualOptimal table1DecisionMatrix dmuB 1 π Q P ∧
      peerSumInput table1DecisionMatrix π 0 = 667 / 1200 ∧
      sptBenchmarkInput table1DecisionMatrix dmuB Q 0 = 1) ∧
    ∀ π Q P, IsSPTDualOptimal table1DecisionMatrix dmuB 1 π Q P →
      peerSumInput table1DecisionMatrix π 0 <
        sptBenchmarkInput table1DecisionMatrix dmuB Q 0 := by
  refine ⟨⟨dmuBSPTPi, dmuBSPTQ, dmuBSPTP, dmuBSPT_dualOptimal, ?_,
    by simp [sptBenchmarkInput_def, dmuBSPTQ]⟩, fun π Q P hOpt ↦ ?_⟩
  · rw [peerSumInput_eq_sum_erase dmuBSPT_dualFeasible.pi_self, sum_erase_dmuB_mul_dmuBSPTPi]
    simp only [table1DecisionMatrix_input, table1Input_0_dmuA]; norm_num
  · obtain ⟨hcs1, hcs2, -, -⟩ :=
      (spt_complementary_slackness_iff hOpt.feasible dmuBSPT_primalFeasible).mp
        (sptVirtualGap_eq_tapObj_of_optimal dmuBSPT_primalOptimal hOpt).symm
    obtain ⟨hg0, -, hg3, hg4, hg5⟩ := dmuBSPT_gap_neg_of_other
    have hQ0 : Q 0 = 0 := by
      have h20 := hcs2 0
      simp only [Fin.isValue, dmuBSPTV, ↓reduceIte, table1DecisionMatrix_input, table1Input_0_dmuB,
        mul_zero, sub_zero, one_mul] at h20; exact h20
    have hQ1 : Q 1 = 0 := by
      have h21 := hcs2 1
      simp only [Fin.isValue, dmuBSPTV, one_ne_zero, ↓reduceIte, table1DecisionMatrix_input,
        table1Input_1_dmuB] at h21; linarith
    have hpi0 : π 0 = 0 := (mul_eq_zero.mp (hcs1 0 (by decide))).resolve_left hg0.ne
    have hpi2 : π 2 = 0 := hOpt.feasible.pi_self
    have hpi3 : π 3 = 0 := (mul_eq_zero.mp (hcs1 3 (by decide))).resolve_left hg3.ne
    have hpi4 : π 4 = 0 := (mul_eq_zero.mp (hcs1 4 (by decide))).resolve_left hg4.ne
    have hpi5 : π 5 = 0 := (mul_eq_zero.mp (hcs1 5 (by decide))).resolve_left hg5.ne
    have hin1 := hOpt.feasible.input_le 1
    have hsum1 : (∑ j ∈ Finset.univ.erase dmuB, table1DecisionMatrix.input 1 j * π j) =
        120 * π 1 := by
      rw [← peerSumInput_eq_sum_erase hOpt.feasible.pi_self, peerSumInput_def, Fin.sum_univ_six]
      simp [hpi0, hpi2, hpi3, hpi4, hpi5]
    rw [hsum1, hQ1] at hin1
    simp only [table1DecisionMatrix_input, table1Input_1_dmuB, zero_mul, add_zero] at hin1
    have hpeer0 : peerSumInput table1DecisionMatrix π 0 = (23 / 10) * π 1 := by
      rw [peerSumInput_def, Fin.sum_univ_six]; simp [hpi0, hpi2, hpi3, hpi4, hpi5]
    rw [hpeer0, sptBenchmarkInput_def, hQ0]
    simp only [table1DecisionMatrix_input, table1Input_0_dmuB, add_zero, mul_one]; linarith
end

section
variable {I R : Type*}

private lemma exists_pos_scale_upper_bounds [Finite I] [Finite R]
    (x' : I → ℝ) (y' : R → ℝ) (v : I → ℝ) (u : R → ℝ) {τ' : ℝ} (hτ' : 0 < τ') :
    ∃ c : ℝ, 0 < c ∧ (∀ i, x' i * (c • v) i ≤ τ') ∧ ∀ r, y' r * (c • u) r ≤ τ' := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite R
  let S : Finset ℝ := insert 1
    (Finset.univ.image (fun i ↦ x' i * v i) ∪ Finset.univ.image (fun r ↦ y' r * u r))
  let M : ℝ := S.max' (Finset.insert_nonempty _ _)
  have hM0 : 0 < M := zero_lt_one.trans_le (Finset.le_max' S 1 (Finset.mem_insert_self 1 _))
  have hc : 0 < τ' / M := div_pos hτ' hM0
  refine ⟨τ' / M, hc, fun i ↦ ?_, fun r ↦ ?_⟩
  · dsimp only [Pi.smul_apply, smul_eq_mul]
    rcases le_or_gt (x' i * v i) 0 with _ | _
    · nlinarith
    · nlinarith [Finset.le_max' S _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)))), div_mul_cancel₀ τ' hM0.ne']
  · dsimp only [Pi.smul_apply, smul_eq_mul]
    rcases le_or_gt (y' r * u r) 0 with _ | _
    · nlinarith
    · nlinarith [Finset.le_max' S _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ r)))), div_mul_cancel₀ τ' hM0.ne']
end

section
variable {I R J : Type*} [Fintype J] [DecidableEq J]

private lemma replaceDMU_isSPTDualFeasible_zero {D : DecisionMatrix I R J} {o : J} {π : J → ℝ}
    {x' : I → ℝ} {y' : R → ℝ} {hx' : ∀ i, 0 < x' i} {hy' : ∀ r, 0 < y' r}
    (hpi_o : π o = 0) (hpi_nn : ∀ j, 0 ≤ π j) (hin : ∀ i, peerSumInput D π i ≤ x' i)
    (hout : ∀ r, peerSumOutput D π r = y' r) :
    IsSPTDualFeasible (D.replaceDMU o x' y' hx' hy') o π 0 0 := by
  refine isSPTDualFeasible_iff.mpr ⟨fun i ↦ ?_, fun r ↦ ?_, hpi_o, hpi_nn,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  · have hs : (∑ j ∈ Finset.univ.erase o, (D.replaceDMU o x' y' hx' hy').input i j * π j) =
        peerSumInput D π i := by
      rw [peerSumInput_eq_sum_erase hpi_o]; exact Finset.sum_congr rfl fun j hj ↦ by
        rw [DecisionMatrix.replaceDMU_input_ne _ _ _ _ _ _ _ (Finset.mem_erase.mp hj).1]
    rw [hs, DecisionMatrix.replaceDMU_input_self]; simp only [Pi.zero_apply, zero_mul, add_zero]
    linarith [hin i]
  · have hs : (∑ j ∈ Finset.univ.erase o, (D.replaceDMU o x' y' hx' hy').output r j * π j) =
        peerSumOutput D π r := by
      rw [peerSumOutput_eq_sum_erase hpi_o]; exact Finset.sum_congr rfl fun j hj ↦ by
        rw [DecisionMatrix.replaceDMU_output_ne _ _ _ _ _ _ _ (Finset.mem_erase.mp hj).1]
    rw [hs, DecisionMatrix.replaceDMU_output_self, hout r]; simp
end

section
variable {I R J : Type*} [Fintype I] [Fintype R] [DecidableEq J]

private lemma replaceDMU_sptGap_eq {D : DecisionMatrix I R J} {o j : J} (hj : j ≠ o)
    (x' : I → ℝ) (y' : R → ℝ) (hx' : ∀ i, 0 < x' i) (hy' : ∀ r, 0 < y' r) (v : I → ℝ)
    (u : R → ℝ) : sptVirtualGap (D.replaceDMU o x' y' hx' hy') v u j = sptVirtualGap D v u j := by
  rw [sptVirtualGap_def, sptVirtualGap_def, pvInput_def, pvInput_def, pvOutput_def, pvOutput_def]
  have hi : (∑ i, v i * (D.replaceDMU o x' y' hx' hy').input i j) = ∑ i, v i * D.input i j :=
    Finset.sum_congr rfl fun i _ ↦ by rw [DecisionMatrix.replaceDMU_input_ne _ _ _ _ _ _ _ hj]
  have hr : (∑ r, u r * (D.replaceDMU o x' y' hx' hy').output r j) = ∑ r, u r * D.output r j :=
    Finset.sum_congr rfl fun r _ ↦ by rw [DecisionMatrix.replaceDMU_output_ne _ _ _ _ _ _ _ hj]
  rw [hi, hr]

private lemma replaceDMU_stscGap_eq {D : DecisionMatrix I R J} {o j : J} (hj : j ≠ o)
    (x' : I → ℝ) (y' : R → ℝ) (hx' : ∀ i, 0 < x' i) (hy' : ∀ r, 0 < y' r) (v : I → ℝ)
    (u : R → ℝ) (w : ℝ) :
    stscVirtualGap (D.replaceDMU o x' y' hx' hy') v u w j = stscVirtualGap D v u w j := by
  have hs : sptVirtualGap (D.replaceDMU o x' y' hx' hy') v u j = sptVirtualGap D v u j :=
    replaceDMU_sptGap_eq hj x' y' hx' hy' v u
  rw [sptVirtualGap_def, sptVirtualGap_def] at hs; rw [stscVirtualGap_def, stscVirtualGap_def, hs]

private lemma replaceDMU_pv_benchmark_eq {D : DecisionMatrix I R J} {o : J} {τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {Q : I → ℝ} {P : R → ℝ}
    {hx' : ∀ i, 0 < sptBenchmarkInput D o Q i} {hy' : ∀ r, 0 < sptBenchmarkOutput D o P r}
    (hcs2 : ∀ i, (τ - D.input i o * v i) * Q i = 0)
    (hcs3 : ∀ r, (τ - D.output r o * u r) * P r = 0) :
    let D' := D.replaceDMU o (sptBenchmarkInput D o Q) (sptBenchmarkOutput D o P) hx' hy'
    pvInput D' v o = pvInput D v o + (∑ i, Q i * τ) ∧
      pvOutput D' u o = pvOutput D u o - ∑ r, P r * τ := by
  intro D'; refine ⟨?_, ?_⟩
  · rw [pvInput_def, pvInput_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [DecisionMatrix.replaceDMU_input_self, sptBenchmarkInput_def]
    linarith [hcs2 i, mul_add (v i * D.input i o) 1 (Q i)]
  · rw [pvOutput_def, pvOutput_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [DecisionMatrix.replaceDMU_output_self, sptBenchmarkOutput_def]
    linarith [hcs3 r, mul_sub (u r * D.output r o) 1 (P r)]
end

variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J] [DecidableEq J]

/-- Replacing DMU `o` by `(sptBenchmarkInput D o Q, sptBenchmarkOutput D o P)` (when `∀ r, P r < 1`)
makes `(π, 0, 0)` optimal with zero TAP objective at every `0 ≤ τ'`. -/
theorem spt_adjusted_dualOptimal {D : DecisionMatrix I R J} {o : J} {π : J → ℝ} {Q : I → ℝ}
    {P : R → ℝ} (hD : IsSPTDualFeasible D o π Q P) (hP1 : ∀ r, P r < 1)
    {τ' : ℝ} (hτ' : 0 ≤ τ') :
    let hx' : ∀ i, 0 < sptBenchmarkInput D o Q i := fun i ↦ by
      rw [sptBenchmarkInput_def]; exact mul_pos (D.input_pos i o) (by linarith [hD.q_nonneg i])
    let hy' : ∀ r, 0 < sptBenchmarkOutput D o P r := fun r ↦ by
      rw [sptBenchmarkOutput_def]; exact mul_pos (D.output_pos r o) (by linarith [hP1 r])
    IsSPTDualOptimal (D.replaceDMU o (sptBenchmarkInput D o Q) (sptBenchmarkOutput D o P) hx' hy')
      o τ' π 0 0 :=
  isSPTDualOptimal_iff.mpr ⟨replaceDMU_isSPTDualFeasible_zero hD.pi_self hD.pi_nonneg
    (spt_peerSumInput_le_benchmark hD) (spt_peerSumOutput_eq_benchmark hD),
    fun _ _ _ h' ↦ by simpa [tapObj_def] using tapObj_nonneg hτ' h'.q_nonneg h'.p_nonneg⟩

/-- On the benchmark-adjusted matrix, every `sPT` dual/primal optimal solution at `0 ≤ τ'` has zero
objective value. -/
theorem spt_adjusted_zero_gap {D : DecisionMatrix I R J} {o : J} {π : J → ℝ} {Q : I → ℝ}
    {P : R → ℝ} (hD : IsSPTDualFeasible D o π Q P) (hP1 : ∀ r, P r < 1)
    {τ' : ℝ} (hτ' : 0 ≤ τ') :
    let hx' : ∀ i, 0 < sptBenchmarkInput D o Q i := fun i ↦ by
      rw [sptBenchmarkInput_def]; exact mul_pos (D.input_pos i o) (by linarith [hD.q_nonneg i])
    let hy' : ∀ r, 0 < sptBenchmarkOutput D o P r := fun r ↦ by
      rw [sptBenchmarkOutput_def]; exact mul_pos (D.output_pos r o) (by linarith [hP1 r])
    let D' := D.replaceDMU o (sptBenchmarkInput D o Q) (sptBenchmarkOutput D o P) hx' hy'
    (∀ π' Q' P', IsSPTDualOptimal D' o τ' π' Q' P' → tapObj τ' Q' P' = 0) ∧
      ∀ v' u', IsSPTPrimalOptimal D' o τ' v' u' → sptVirtualGap D' v' u' o = 0 := by
  intro hx' hy' D'
  have hOpt0 := spt_adjusted_dualOptimal hD hP1 hτ'
  have htap0 : tapObj τ' (0 : I → ℝ) (0 : R → ℝ) = 0 := by simp [tapObj_def]
  exact ⟨fun _ _ _ h' ↦ le_antisymm ((h'.tapObj_le hOpt0.feasible).trans_eq htap0)
    (tapObj_nonneg hτ' h'.feasible.q_nonneg h'.feasible.p_nonneg),
    fun _ _ hv' ↦ (sptVirtualGap_eq_tapObj_of_optimal hv' hOpt0).trans htap0⟩

private lemma spt_replaceDMU_scaled_optimal {D : DecisionMatrix I R J} {o : J} {τ τ' : ℝ}
    (hτ : 0 ≤ τ) (hτ' : 0 < τ') {v : I → ℝ} {u : R → ℝ} {π : J → ℝ} {Q : I → ℝ}
    (hP : IsSPTPrimalFeasible D o τ v u) (hQ : ∀ i, 0 ≤ Q i) (hα : 0 < pvInput D v o)
    {x' : I → ℝ} {y' : R → ℝ} {hx' : ∀ i, 0 < x' i} {hy' : ∀ r, 0 < y' r}
    (hDFeas' : IsSPTDualFeasible (D.replaceDMU o x' y' hx' hy') o π 0 0)
    (hpvIn' : pvInput (D.replaceDMU o x' y' hx' hy') v o = pvInput D v o + ∑ i, Q i * τ)
    (hgap0 : sptVirtualGap (D.replaceDMU o x' y' hx' hy') v u o = 0) :
    let D' := D.replaceDMU o x' y' hx' hy'
    ∃ c : ℝ, 0 < c ∧ IsSPTPrimalOptimal D' o τ' (c • v) (c • u) ∧
      sptVirtualGap D' (c • v) (c • u) o = 0 ∧
      0 < pvInput D' (c • v) o ∧ ptEfficiency D' (c • v) (c • u) o = 1 := by
  intro D'
  obtain ⟨c, hc, hin_c, hout_c⟩ := exists_pos_scale_upper_bounds x' y' v u hτ'
  have hFeas' : IsSPTPrimalFeasible D' o τ' (c • v) (c • u) :=
    isSPTPrimalFeasible_iff.mpr ⟨fun j hj ↦ by
      have hjo := (Finset.mem_erase.mp hj).1
      rw [sptVirtualGap_smul, replaceDMU_sptGap_eq hjo]
      exact mul_nonpos_of_nonneg_of_nonpos hc.le (hP.gap_le_zero hjo),
      fun i ↦ by rw [DecisionMatrix.replaceDMU_input_self]; exact hin_c i,
      fun r ↦ by rw [DecisionMatrix.replaceDMU_output_self]; exact hout_c r,
      fun i ↦ mul_nonneg hc.le (hP.v_nonneg i)⟩
  have hgap_c : sptVirtualGap D' (c • v) (c • u) o = 0 := by
    rw [sptVirtualGap_smul, hgap0, mul_zero]
  have hOpt' := spt_primalOptimal_of_eq hDFeas' hFeas' (by rw [hgap_c]; simp [tapObj_def])
  have hQsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ mul_nonneg (hQ i) hτ
  have hpv_pos : 0 < pvInput D' (c • v) o := by
    rw [pvInput_smul, hpvIn']; exact mul_pos hc (by linarith)
  refine ⟨c, hc, hOpt', hgap_c, hpv_pos, ?_⟩
  rw [ptEfficiency_def]; rw [sptVirtualGap_def] at hgap_c
  rw [show pvOutput D' (c • u) o = pvInput D' (c • v) o by linarith, div_self hpv_pos.ne']

private lemma replaceDMU_pv_peerSum_eq {D : DecisionMatrix I R J} {o : J} {τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hD : IsSPTDualFeasible D o π Q P)
    {hx' : ∀ i, 0 < peerSumInput D π i} {hy' : ∀ r, 0 < peerSumOutput D π r}
    (hcs2 : ∀ i, (τ - D.input i o * v i) * Q i = 0)
    (hcs3 : ∀ r, (τ - D.output r o * u r) * P r = 0)
    (hcs4 : ∀ i, v i * (-(∑ j ∈ Finset.univ.erase o, D.input i j * π j) +
      Q i * D.input i o + D.input i o) = 0) :
    let D' := D.replaceDMU o (peerSumInput D π) (peerSumOutput D π) hx' hy'
    pvInput D' v o = pvInput D v o + (∑ i, Q i * τ) ∧
      pvOutput D' u o = pvOutput D u o - ∑ r, P r * τ := by
  intro D'; refine ⟨?_, ?_⟩
  · rw [pvInput_def, pvInput_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [DecisionMatrix.replaceDMU_input_self, peerSumInput_eq_sum_erase hD.pi_self]
    linarith [hcs2 i, hcs4 i]
  · rw [pvOutput_def, pvOutput_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [DecisionMatrix.replaceDMU_output_self, spt_peerSumOutput_eq_benchmark hD r,
      sptBenchmarkOutput_def]
    linarith [hcs3 r, mul_sub (u r * D.output r o) 1 (P r)]

/-- Adjusted `sPT` efficiency equals `1` at
`(sptBenchmarkInput D o Q, sptBenchmarkOutput D o P)`. -/
theorem spt_adjusted_efficiency_eq_one [Nonempty R] [Nontrivial J] {D : DecisionMatrix I R J}
    {o : J} {τ : ℝ} (hτ : 0 < τ) {v : I → ℝ} {u : R → ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsSPTPrimalOptimal D o τ v u) (hD : IsSPTDualOptimal D o τ π Q P)
    (hα : 0 < pvInput D v o) {τ' : ℝ} (hτ' : 0 < τ') :
    let hx' : ∀ i, 0 < sptBenchmarkInput D o Q i := fun i ↦ by
      rw [sptBenchmarkInput_def]
      exact mul_pos (D.input_pos i o) (by linarith [hD.feasible.q_nonneg i])
    let hy' : ∀ r, 0 < sptBenchmarkOutput D o P r := fun r ↦ by
      rw [sptBenchmarkOutput_def]
      exact mul_pos (D.output_pos r o)
        (by linarith [(exists_pos_pi_of_isSPTDualOptimal hτ (exists_ne o) hD).2.2 r])
    let D' := D.replaceDMU o (sptBenchmarkInput D o Q) (sptBenchmarkOutput D o P) hx' hy'
    ∃ c : ℝ, 0 < c ∧ IsSPTPrimalOptimal D' o τ' (c • v) (c • u) ∧
      sptVirtualGap D' (c • v) (c • u) o = 0 ∧
      0 < pvInput D' (c • v) o ∧ ptEfficiency D' (c • v) (c • u) o = 1 := by
  intro hx' hy' D'
  have hP1 : ∀ r, P r < 1 := (exists_pos_pi_of_isSPTDualOptimal hτ (exists_ne o) hD).2.2
  have hEq := (sptVirtualGap_eq_tapObj_of_optimal hP hD).symm
  obtain ⟨-, hcs2, hcs3, -⟩ := (spt_complementary_slackness_iff hD.feasible hP.feasible).mp hEq
  obtain ⟨hpvIn', hpvOut'⟩ := replaceDMU_pv_benchmark_eq (hx' := hx') (hy' := hy') hcs2 hcs3
  exact spt_replaceDMU_scaled_optimal hτ.le hτ' hP.feasible hD.feasible.q_nonneg hα
    (spt_adjusted_dualOptimal hD.feasible hP1 hτ'.le).feasible hpvIn'
    (by
      rw [sptVirtualGap_def, hpvIn', hpvOut']
      rw [tapObj_def, sptVirtualGap_def] at hEq
      linarith)

/-- Peer-sum counterpart of `spt_adjusted_efficiency_eq_one`: replacing DMU `o` by
`(peerSumInput D π, peerSumOutput D π)` yields optimal TAP `0` and `ptEfficiency = 1`. -/
theorem spt_peerAdjusted_efficiency_eq_one [Nonempty R] [Nontrivial J] {D : DecisionMatrix I R J}
    {o : J} {τ : ℝ} (hτ : 0 < τ) {v : I → ℝ} {u : R → ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsSPTPrimalOptimal D o τ v u) (hD : IsSPTDualOptimal D o τ π Q P)
    (hα : 0 < pvInput D v o) {τ' : ℝ} (hτ' : 0 < τ') :
    let hx' : ∀ i, 0 < peerSumInput D π i := fun i ↦ by
      obtain ⟨j₁, _, hj₁⟩ := (exists_pos_pi_of_isSPTDualOptimal hτ (exists_ne o) hD).1
      rw [peerSumInput_def]
      exact (mul_pos (D.input_pos i j₁) hj₁).trans_le (Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (D.input_nonneg i j) (hD.feasible.pi_nonneg j)) (Finset.mem_univ j₁))
    let hy' : ∀ r, 0 < peerSumOutput D π r := fun r ↦ by
      obtain ⟨j₁, _, hj₁⟩ := (exists_pos_pi_of_isSPTDualOptimal hτ (exists_ne o) hD).1
      rw [peerSumOutput_def]
      exact (mul_pos (D.output_pos r j₁) hj₁).trans_le (Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (D.output_nonneg r j) (hD.feasible.pi_nonneg j)) (Finset.mem_univ j₁))
    let D' := D.replaceDMU o (peerSumInput D π) (peerSumOutput D π) hx' hy'
    IsSPTDualOptimal D' o τ' π 0 0 ∧
      ∃ c : ℝ, 0 < c ∧ IsSPTPrimalOptimal D' o τ' (c • v) (c • u) ∧
        sptVirtualGap D' (c • v) (c • u) o = 0 ∧
        0 < pvInput D' (c • v) o ∧ ptEfficiency D' (c • v) (c • u) o = 1 := by
  intro hx' hy' D'
  have hDFeas' : IsSPTDualFeasible D' o π 0 0 := replaceDMU_isSPTDualFeasible_zero
    hD.feasible.pi_self hD.feasible.pi_nonneg (fun _ ↦ le_rfl) (fun _ ↦ rfl)
  have hEq := (sptVirtualGap_eq_tapObj_of_optimal hP hD).symm
  obtain ⟨-, hcs2, hcs3, hcs4⟩ := (spt_complementary_slackness_iff hD.feasible hP.feasible).mp hEq
  obtain ⟨hpvIn', hpvOut'⟩ :=
    replaceDMU_pv_peerSum_eq hD.feasible (hx' := hx') (hy' := hy') hcs2 hcs3 hcs4
  exact ⟨isSPTDualOptimal_iff.mpr ⟨hDFeas',
    fun _ _ _ h' ↦ by simpa [tapObj_def] using tapObj_nonneg hτ'.le h'.q_nonneg h'.p_nonneg⟩,
    spt_replaceDMU_scaled_optimal hτ.le hτ' hP.feasible hD.feasible.q_nonneg hα hDFeas' hpvIn' (by
      rw [sptVirtualGap_def, hpvIn', hpvOut']
      rw [tapObj_def, sptVirtualGap_def] at hEq
      linarith)⟩

/-- Replacing DMU `o` by `(sptBenchmarkInput D o Q, sptBenchmarkOutput D o P)` makes `(π, 0, 0)`
optimal for `sTSc` with zero TAP objective at every `0 ≤ τ'`. -/
theorem stsc_adjusted_dualOptimal {D : DecisionMatrix I R J} {o : J} {κ : ℝ} (hκ : 0 < κ)
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} (hD : IsSTScDualFeasible D o κ π Q P)
    {τ' : ℝ} (hτ' : 0 ≤ τ') :
    let hx' := sptBenchmarkInput_pos_of_isSTScDualFeasible hD
    let hy' := sptBenchmarkOutput_pos_of_isSTScDualFeasible hκ hD
    IsSTScDualOptimal (D.replaceDMU o (sptBenchmarkInput D o Q) (sptBenchmarkOutput D o P) hx' hy')
      o κ τ' π 0 0 :=
  isSTScDualOptimal_iff.mpr ⟨isSTScDualFeasible_iff.mpr ⟨replaceDMU_isSPTDualFeasible_zero
    hD.sptFeasible.pi_self hD.sptFeasible.pi_nonneg (spt_peerSumInput_le_benchmark hD.sptFeasible)
    (spt_peerSumOutput_eq_benchmark hD.sptFeasible), hD.sum_erase_pi_eq⟩,
    fun _ _ _ h' ↦ by
      simpa [tapObj_def] using tapObj_nonneg hτ' h'.sptFeasible.q_nonneg h'.sptFeasible.p_nonneg⟩

/-- On the benchmark-adjusted matrix, every `sTSc` dual/primal optimal solution at `0 ≤ τ'` has
zero objective value. -/
theorem stsc_adjusted_zero_gap {D : DecisionMatrix I R J} {o : J} {κ : ℝ} (hκ : 0 < κ)
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} (hD : IsSTScDualFeasible D o κ π Q P)
    {τ' : ℝ} (hτ' : 0 ≤ τ') :
    let hx' := sptBenchmarkInput_pos_of_isSTScDualFeasible hD
    let hy' := sptBenchmarkOutput_pos_of_isSTScDualFeasible hκ hD
    let D' := D.replaceDMU o (sptBenchmarkInput D o Q) (sptBenchmarkOutput D o P) hx' hy'
    (∀ π' Q' P', IsSTScDualOptimal D' o κ τ' π' Q' P' → tapObj τ' Q' P' = 0) ∧
      ∀ v' u' w', IsSTScPrimalOptimal D' o κ τ' v' u' w' → stscObj D' o κ v' u' w' = 0 := by
  intro hx' hy' D'
  have hOpt0 := stsc_adjusted_dualOptimal hκ hD hτ'
  have htap0 : tapObj τ' (0 : I → ℝ) (0 : R → ℝ) = 0 := by simp [tapObj_def]
  exact ⟨fun _ _ _ h' ↦ le_antisymm ((h'.tapObj_le hOpt0.feasible).trans_eq htap0)
    (tapObj_nonneg hτ' h'.feasible.sptFeasible.q_nonneg h'.feasible.sptFeasible.p_nonneg),
    fun _ _ _ hv' ↦ (stscObj_eq_tapObj_of_optimal hv' hOpt0).trans htap0⟩

private def HasAdjustedSTScUnitEfficiency (D' : DecisionMatrix I R J) (o : J) (κ τ' : ℝ)
    (v : I → ℝ) (u : R → ℝ) (w : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ IsSTScPrimalOptimal D' o κ τ' (c • v) (c • u) (c * w) ∧
    stscObj D' o κ (c • v) (c • u) (c * w) = 0 ∧
    ∀ γ : ℝ, superAvInput D' (c • v) γ (κ * (c * w)) o =
        superAvOutput D' (c • u) γ (κ * (c * w)) o ∧
      (superAvOutput D' (c • u) γ (κ * (c * w)) o ≠ 0 →
        stscEfficiency D' (c • v) (c • u) γ (κ * (c * w)) o = 1)

private lemma stsc_replaceDMU_scaled_optimal {D : DecisionMatrix I R J} {o : J} {κ τ τ' : ℝ}
    (hτ' : 0 < τ') {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ}
    (hP : IsSTScPrimalFeasible D o τ v u w)
    {x' : I → ℝ} {y' : R → ℝ} {hx' : ∀ i, 0 < x' i} {hy' : ∀ r, 0 < y' r}
    (hDFeas' : IsSTScDualFeasible (D.replaceDMU o x' y' hx' hy') o κ π 0 0)
    (hobj0 : stscObj (D.replaceDMU o x' y' hx' hy') o κ v u w = 0) :
    HasAdjustedSTScUnitEfficiency (D.replaceDMU o x' y' hx' hy') o κ τ' v u w := by
  set D' := D.replaceDMU o x' y' hx' hy'
  obtain ⟨c, hc, hin_c, hout_c⟩ := exists_pos_scale_upper_bounds x' y' v u hτ'
  have hFeas' : IsSTScPrimalFeasible D' o τ' (c • v) (c • u) (c * w) :=
    isSTScPrimalFeasible_iff.mpr ⟨fun j hj ↦ by
      have hjo := (Finset.mem_erase.mp hj).1
      rw [stscVirtualGap_smul, replaceDMU_stscGap_eq hjo]
      exact mul_nonpos_of_nonneg_of_nonpos hc.le (hP.gap_le_zero hjo),
      fun i ↦ by rw [DecisionMatrix.replaceDMU_input_self]; exact hin_c i,
      fun r ↦ by rw [DecisionMatrix.replaceDMU_output_self]; exact hout_c r,
      fun i ↦ mul_nonneg hc.le (hP.v_nonneg i)⟩
  have hobj_c : stscObj D' o κ (c • v) (c • u) (c * w) = 0 := by rw [stscObj_smul, hobj0, mul_zero]
  refine ⟨c, hc, stsc_primalOptimal_of_eq hDFeas' hFeas' (by rw [hobj_c]; simp [tapObj_def]),
    hobj_c, fun γ ↦ ?_⟩
  have hdiff := superAvOutput_sub_superAvInput_eq_stscObj D' o κ (c • v) (c • u) γ (c * w)
  have heq_av : superAvInput D' (c • v) γ (κ * (c * w)) o =
      superAvOutput D' (c • u) γ (κ * (c * w)) o := by linarith
  exact ⟨heq_av, fun hne ↦ by rw [stscEfficiency_def, heq_av, div_self hne]⟩

/-- Adjusted `sTSc` efficiency equals `1` when DMU `o` is replaced by
`(sptBenchmarkInput D o Q, sptBenchmarkOutput D o P)`. -/
theorem stsc_adjusted_efficiency_eq_one {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ}
    (hκ : 0 < κ) {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsSTScPrimalOptimal D o κ τ v u w) (hD : IsSTScDualOptimal D o κ τ π Q P)
    {τ' : ℝ} (hτ' : 0 < τ') :
    let hx' := sptBenchmarkInput_pos_of_isSTScDualFeasible hD.feasible
    let hy' := sptBenchmarkOutput_pos_of_isSTScDualFeasible hκ hD.feasible
    let D' := D.replaceDMU o (sptBenchmarkInput D o Q) (sptBenchmarkOutput D o P) hx' hy'
    ∃ c : ℝ, 0 < c ∧ IsSTScPrimalOptimal D' o κ τ' (c • v) (c • u) (c * w) ∧
      stscObj D' o κ (c • v) (c • u) (c * w) = 0 ∧
      ∀ γ : ℝ, superAvInput D' (c • v) γ (κ * (c * w)) o =
          superAvOutput D' (c • u) γ (κ * (c * w)) o ∧
        (superAvOutput D' (c • u) γ (κ * (c * w)) o ≠ 0 →
          stscEfficiency D' (c • v) (c • u) γ (κ * (c * w)) o = 1) := by
  intro hx' hy' D'
  have hEq := (stscObj_eq_tapObj_of_optimal hP hD).symm
  obtain ⟨-, hcs2, hcs3, -⟩ := (stsc_complementary_slackness_iff hD.feasible hP.feasible).mp hEq
  obtain ⟨hpvIn', hpvOut'⟩ := replaceDMU_pv_benchmark_eq (hx' := hx') (hy' := hy') hcs2 hcs3
  exact stsc_replaceDMU_scaled_optimal hτ' hP.feasible
    (stsc_adjusted_dualOptimal hκ hD.feasible hτ'.le).feasible
    (by rw [stscObj_def, hpvIn', hpvOut']; rw [tapObj_def, stscObj_def] at hEq; linarith)

/-- Peer-sum counterpart of `stsc_adjusted_zero_gap`: replacing DMU `o` by
`(peerSumInput D π, peerSumOutput D π)` yields optimal TAP and TVG objectives equal to `0`. -/
theorem stsc_peerAdjusted_zero_gap {D : DecisionMatrix I R J} {o : J} {κ : ℝ} (hκ : 0 < κ)
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} (hD : IsSTScDualFeasible D o κ π Q P)
    {τ' : ℝ} (hτ' : 0 ≤ τ') :
    let hx' := peerSumInput_pos_of_isSTScDualFeasible hκ hD
    let hy' := peerSumOutput_pos_of_isSTScDualFeasible hκ hD
    let D' := D.replaceDMU o (peerSumInput D π) (peerSumOutput D π) hx' hy'
    IsSTScDualOptimal D' o κ τ' π 0 0 ∧
      (∀ π' Q' P', IsSTScDualOptimal D' o κ τ' π' Q' P' → tapObj τ' Q' P' = 0) ∧
      ∀ v' u' w', IsSTScPrimalOptimal D' o κ τ' v' u' w' → stscObj D' o κ v' u' w' = 0 := by
  intro hx' hy' D'
  have hOpt0 : IsSTScDualOptimal D' o κ τ' π 0 0 := isSTScDualOptimal_iff.mpr
    ⟨isSTScDualFeasible_iff.mpr ⟨replaceDMU_isSPTDualFeasible_zero hD.sptFeasible.pi_self
      hD.sptFeasible.pi_nonneg (fun _ ↦ le_rfl) (fun _ ↦ rfl), hD.sum_erase_pi_eq⟩,
    fun _ _ _ h' ↦ by
      simpa [tapObj_def] using tapObj_nonneg hτ' h'.sptFeasible.q_nonneg h'.sptFeasible.p_nonneg⟩
  have htap0 : tapObj τ' (0 : I → ℝ) (0 : R → ℝ) = 0 := by simp [tapObj_def]
  exact ⟨hOpt0, fun _ _ _ h' ↦ le_antisymm ((h'.tapObj_le hOpt0.feasible).trans_eq htap0)
    (tapObj_nonneg hτ' h'.feasible.sptFeasible.q_nonneg h'.feasible.sptFeasible.p_nonneg),
    fun _ _ _ hv' ↦ (stscObj_eq_tapObj_of_optimal hv' hOpt0).trans htap0⟩

/-- Peer-sum counterpart of `stsc_adjusted_efficiency_eq_one`. -/
theorem stsc_peerAdjusted_efficiency_eq_one {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ}
    (hκ : 0 < κ) {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsSTScPrimalOptimal D o κ τ v u w) (hD : IsSTScDualOptimal D o κ τ π Q P)
    {τ' : ℝ} (hτ' : 0 < τ') :
    let hx' := peerSumInput_pos_of_isSTScDualFeasible hκ hD.feasible
    let hy' := peerSumOutput_pos_of_isSTScDualFeasible hκ hD.feasible
    let D' := D.replaceDMU o (peerSumInput D π) (peerSumOutput D π) hx' hy'
    ∃ c : ℝ, 0 < c ∧ IsSTScPrimalOptimal D' o κ τ' (c • v) (c • u) (c * w) ∧
      stscObj D' o κ (c • v) (c • u) (c * w) = 0 ∧
      ∀ γ : ℝ, superAvInput D' (c • v) γ (κ * (c * w)) o =
          superAvOutput D' (c • u) γ (κ * (c * w)) o ∧
        (superAvOutput D' (c • u) γ (κ * (c * w)) o ≠ 0 →
          stscEfficiency D' (c • v) (c • u) γ (κ * (c * w)) o = 1) := by
  intro hx' hy' D'
  have hEq := (stscObj_eq_tapObj_of_optimal hP hD).symm
  obtain ⟨-, hcs2, hcs3, hcs4⟩ := (stsc_complementary_slackness_iff hD.feasible hP.feasible).mp hEq
  obtain ⟨hpvIn', hpvOut'⟩ :=
    replaceDMU_pv_peerSum_eq hD.feasible.sptFeasible (hx' := hx') (hy' := hy') hcs2 hcs3 hcs4
  exact stsc_replaceDMU_scaled_optimal hτ' hP.feasible
    (stsc_peerAdjusted_zero_gap hκ hD.feasible hτ'.le).1.feasible
    (by rw [stscObj_def, hpvIn', hpvOut']; rw [tapObj_def, stscObj_def] at hEq; linarith)

end AdjustedEfficiency

/-! ### 3. 2D Super-Efficiency Triangle Decomposition -/

section SuperTriangle
variable {I R J : Type*} [Fintype I] [Fintype R]

/-- Point `Bc = (superAvInput, superAvOutput)` in the 2D super-efficiency virtual-scale plane. -/
def stscPointB (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ) (γ ω : ℝ) (o : J) : ℝ × ℝ :=
  (superAvInput D v γ ω o, superAvOutput D u γ ω o)

/-- Super-efficiency anchor point `APc = (-(1 - γ) * ω, γ * ω)`. -/
def stscAnchorPoint (γ ω : ℝ) : ℝ × ℝ := (-(1 - γ) * ω, γ * ω)

/-- Vector from `APc` to `Bc` in the 2D super-efficiency virtual-scale plane. -/
def stscVectorAPToB (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ) (γ ω : ℝ) (o : J) :
    ℝ × ℝ :=
  ((stscPointB D v u γ ω o).1 - (stscAnchorPoint γ ω).1,
    (stscPointB D v u γ ω o).2 - (stscAnchorPoint γ ω).2)

theorem stscPointB_def (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ) (γ ω : ℝ) (o : J) :
    stscPointB D v u γ ω o = (superAvInput D v γ ω o, superAvOutput D u γ ω o) := rfl

@[simp, grind =] theorem stscPointB_fst (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ)
    (γ ω : ℝ) (o : J) : (stscPointB D v u γ ω o).1 = superAvInput D v γ ω o := rfl

@[simp, grind =] theorem stscPointB_snd (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ)
    (γ ω : ℝ) (o : J) : (stscPointB D v u γ ω o).2 = superAvOutput D u γ ω o := rfl

theorem stscAnchorPoint_def (γ ω : ℝ) : stscAnchorPoint γ ω = (-(1 - γ) * ω, γ * ω) := rfl

@[simp, grind =] theorem stscAnchorPoint_fst (γ ω : ℝ) :
    (stscAnchorPoint γ ω).1 = -(1 - γ) * ω := rfl

@[simp, grind =] theorem stscAnchorPoint_snd (γ ω : ℝ) :
    (stscAnchorPoint γ ω).2 = γ * ω := rfl

theorem stscVectorAPToB_def (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ) (γ ω : ℝ) (o : J) :
    stscVectorAPToB D v u γ ω o =
      ((stscPointB D v u γ ω o).1 - (stscAnchorPoint γ ω).1,
        (stscPointB D v u γ ω o).2 - (stscAnchorPoint γ ω).2) := rfl

@[simp, grind =] theorem stscVectorAPToB_fst (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ)
    (γ ω : ℝ) (o : J) : (stscVectorAPToB D v u γ ω o).1 = pvInput D v o := by
  rw [stscVectorAPToB_def, stscPointB_fst, stscAnchorPoint_fst, superAvInput_def]; ring

@[simp, grind =] theorem stscVectorAPToB_snd (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ)
    (γ ω : ℝ) (o : J) : (stscVectorAPToB D v u γ ω o).2 = pvOutput D u o := by
  rw [stscVectorAPToB_def, stscPointB_snd, stscAnchorPoint_snd, superAvOutput_def]; ring

/-- Vector addition and slope identities for the 2D super-efficiency triangle `(O, APc, Bc)`. -/
theorem stsc_triangle_decomposition (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ)
    (γ ω : ℝ) (o : J) :
    stscPointB D v u γ ω o = stscAnchorPoint γ ω + stscVectorAPToB D v u γ ω o ∧
      stscVectorAPToB D v u γ ω o = (pvInput D v o, pvOutput D u o) ∧
      vecSlope (0, 0) (stscPointB D v u γ ω o) = stscEfficiency D v u γ ω o ∧
      vecSlope (0, 0) (stscAnchorPoint γ ω) = (γ * ω) / (-(1 - γ) * ω) ∧
      vecSlope (stscAnchorPoint γ ω) (stscPointB D v u γ ω o) =
        pvOutput D u o / pvInput D v o :=
  ⟨by ext <;> simp only [Prod.fst_add, Prod.snd_add, stscVectorAPToB_def] <;> ring,
    Prod.ext (stscVectorAPToB_fst D v u γ ω o) (stscVectorAPToB_snd D v u γ ω o),
    by simp [vecSlope_def, stscPointB_def, stscEfficiency_def],
    by simp [vecSlope_def, stscAnchorPoint_def],
    by simp only [vecSlope_def, stscAnchorPoint_def, stscPointB_def, superAvInput_def,
      superAvOutput_def]; ring_nf⟩

end SuperTriangle

end Papers.arxiv_2406_06090.VirtualGapAnalysis
