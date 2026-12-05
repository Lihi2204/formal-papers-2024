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

public import Papers.arxiv_2406_06090.Defs

/-!
# Pure Technical (PT) Model in Virtual Gap Analysis

Duality theory, existence of optimal primal and dual solutions, Step I to Step II goal-price
normalization, pure technical efficiency bounds, benchmark projection onto the Efficiency Equator,
return-to-virtual-scale (RTvS), adjusted-DMU unit efficiency, and equivalence with CRS Additive DEA
for the Pure Technical (PT) model of Liu and Shih (2024), `arXiv:2406.06090v1`.

## Main declarations

- **Weak duality & CS**: `pt_duality_gap_eq`, `pt_weak_duality`, `pt_complementary_slackness_iff`,
  `pt_primalOptimal_of_eq`, `pt_dualOptimal_of_eq`, `pt_price_pos`, `pt_adjustment_cs_input`,
  `pt_adjustment_cs_output`.
- **Strong LP duality**: `ptDual_self_feasible`, `ptDual_bounded`, `pt_strong_duality_eq`,
  `exists_ptPrimalOptimal_and_ptDualOptimal`, `exists_ptDualOptimal_of_ptPrimalOptimal`,
  `exists_ptPrimalOptimal_of_ptDualOptimal`, `ptVirtualGap_eq_zero_of_mem_refPeerSet`.
- **Step I/II & bounds**: `pvInput_pos_of_ptPrimalFeasible`, `pvOutput_pos_of_ptPrimalFeasible`,
  `ptGoalScale`, `ptStepIIGoalPrice`, `ptStepIIV`, `ptStepIIU`, `pt_stepII_primalOptimal`,
  `pt_stepII_dualOptimal`, `pt_efficiency_bounds`, `pt_stepII_efficiency_bounds`.
- **Benchmarks, RTvS & adjusted unit efficiency**: `ptBenchmarkInput_eq_peerSum`,
  `ptBenchmarkOutput_eq_peerSum`, `ptBenchmarkInput_pos`, `ptBenchmarkOutput_pos`,
  `pt_benchmark_virtual_scales_eq`, `ptVirtualTechSet`, `ptRTvS`, `ptRTvS_eq_inv_ptEfficiency`,
  `pt_adjusted_efficiency_eq_one`.
- **CRS Additive DEA equivalence**: `crsAdditiveDEAEquivPTDual`, `crsAdditiveDEA_equiv_ptDual`,
  `crsAdditiveDEAMultiplierEquivPTPrimal`, `crsAdditiveDEAMultiplier_equiv_ptPrimal`.

## Source correspondence

`main.tex` (`arXiv:2406.06090v1`):
- `\label{sec:2.2}`, `\label{Eq:1}`–`\label{Eq:14}`, `\label{thm:1}`: Step I/II PT programs,
  normalization (`ptGoalScale`, `ptStepIIGoalPrice`, `ptStepIIV`, `ptStepIIU`,
  `pt_stepII_primalOptimal`, `pt_stepII_dualOptimal`), and bounds (`pt_efficiency_bounds`,
  `pt_stepII_efficiency_bounds`).
- `\label{Eq:15}`–`\label{Eq:16}`, `\label{thm:2}`: PT benchmarks, peer sums, SIC scalar positivity,
  and adjusted unit efficiency (`ptBenchmarkInput_eq_peerSum`, `ptBenchmarkOutput_eq_peerSum`,
  `ptBenchmarkInput_pos`, `ptBenchmarkOutput_pos`, `firstSICScalar_pos_of_ptDualFeasible`,
  `pt_adjusted_efficiency_eq_one`).
- `\label{sec:2.4}`, `\label{Eq:34}`–`\label{Eq:37}`, `\label{Eq:39}`: strong duality and CS
  (`pt_strong_duality_eq`, `pt_adjustment_cs_input`, `pt_adjustment_cs_output`, `pt_price_pos`,
  `pt_complementary_slackness_iff`, `ptVirtualGap_eq_zero_of_mem_refPeerSet`).
- `\label{sec:2.5.1}`–`\label{sec:2.5.2}`, `\label{Eq:41}`, `\label{Eq:43}`, `\label{Eq:45}`:
  `ptVirtualTechSet`, `pt_benchmark_virtual_scales_eq`, `ptRTvS`, `ptRTvS_eq_inv_ptEfficiency`.
- `\label{appendix: AAAAA}`, `\label{A.3}`–`\label{A.11}`: `crsAdditiveDEA_equiv_ptDual`,
  `crsAdditiveDEAMultiplier_equiv_ptPrimal`.
-/

@[expose] public section
open scoped Matrix
namespace Papers.arxiv_2406_06090.VirtualGapAnalysis

/-! ### 1. PT Weak Duality and Complementary Slackness -/

section PTWeakDualityAndCS
section PricePositivity
variable {I R J : Type*} [Fintype I] [Fintype R]
  {D : DecisionMatrix I R J} {o : J} {τ : ℝ} {v : I → ℝ} {u : R → ℝ}
/-- Every input virtual unit price `v i` is strictly positive whenever `0 < τ` and `(v, u)` is PT
primal feasible. -/
theorem IsPTPrimalFeasible.v_pos (hP : IsPTPrimalFeasible D o τ v u) (hτ : 0 < τ) (i : I) :
    0 < v i := (mul_pos_iff_of_pos_left (D.input_pos i o)).mp (hτ.trans_le (hP.input_ge i))
/-- Every output virtual unit price `u r` is strictly positive whenever `0 < τ` and `(v, u)` is PT
primal feasible. -/
theorem IsPTPrimalFeasible.u_pos (hP : IsPTPrimalFeasible D o τ v u) (hτ : 0 < τ) (r : R) :
    0 < u r := (mul_pos_iff_of_pos_left (D.output_pos r o)).mp (hτ.trans_le (hP.output_ge r))
/-- Every input virtual unit price `v i` is nonnegative whenever `0 ≤ τ` and `(v, u)` is PT primal
feasible. -/
theorem IsPTPrimalFeasible.v_nonneg (hP : IsPTPrimalFeasible D o τ v u) (hτ : 0 ≤ τ) (i : I) :
    0 ≤ v i := nonneg_of_mul_nonneg_right (hτ.trans (hP.input_ge i)) (D.input_pos i o)
/-- Every output virtual unit price `u r` is nonnegative whenever `0 ≤ τ` and `(v, u)` is PT primal
feasible. -/
theorem IsPTPrimalFeasible.u_nonneg (hP : IsPTPrimalFeasible D o τ v u) (hτ : 0 ≤ τ) (r : R) :
    0 ≤ u r := nonneg_of_mul_nonneg_right (hτ.trans (hP.output_ge r)) (D.output_pos r o)
/-- Strict positivity of both input and output virtual unit prices `v` and `u` for any PT primal
feasible pair at goal price `0 < τ`. -/
theorem pt_price_pos (hτ : 0 < τ) (hP : IsPTPrimalFeasible D o τ v u) :
    (∀ i, 0 < v i) ∧ (∀ r, 0 < u r) := ⟨hP.v_pos hτ, hP.u_pos hτ⟩
end PricePositivity

section AdjustmentCS
variable {I R J : Type*} [Fintype J] {D : DecisionMatrix I R J} {o : J}
  {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
/-- Input adjustment complementary-slackness identity: for any PT dual feasible `(π, Q, P)` and any
multiplier vector `v`, `((∑ j, D.input i j * π j) - ptBenchmarkInput D o Q i) * v i = 0`. -/
theorem pt_adjustment_cs_input (hD : IsPTDualFeasible D o π Q P) (v : I → ℝ) (i : I) :
    ((∑ j, D.input i j * π j) - ptBenchmarkInput D o Q i) * v i = 0 := by
  have hi := hD.input_eq i; rw [ptBenchmarkInput_def]
  rw [show (∑ j, D.input i j * π j) - D.input i o * (1 - Q i) = 0 by linarith, zero_mul]
/-- Output adjustment complementary-slackness identity: for any PT dual feasible `(π, Q, P)` and any
multiplier vector `u`, `((∑ j, D.output r j * π j) - ptBenchmarkOutput D o P r) * u r = 0`. -/
theorem pt_adjustment_cs_output (hD : IsPTDualFeasible D o π Q P) (u : R → ℝ) (r : R) :
    ((∑ j, D.output r j * π j) - ptBenchmarkOutput D o P r) * u r = 0 := by
  have hr := hD.output_eq r; rw [ptBenchmarkOutput_def]
  rw [show (∑ j, D.output r j * π j) - D.output r o * (1 + P r) = 0 by linarith, zero_mul]
end AdjustmentCS

section DualityGapAndCS
variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]
  {D : DecisionMatrix I R J} {o : J} {τ : ℝ}
  {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} {v : I → ℝ} {u : R → ℝ}
/-- Exact primal-dual gap identity for the PT model: for any PT dual feasible `(π, Q, P)` and any
`(τ, v, u)`, `ptVirtualGap D v u o - tapObj τ Q P` decomposes into intensity-weighted DMU virtual
gaps plus slack-weighted input and output virtual-price excesses. -/
theorem pt_duality_gap_eq (hD : IsPTDualFeasible D o π Q P) (τ : ℝ) (v : I → ℝ) (u : R → ℝ) :
    ptVirtualGap D v u o - tapObj τ Q P =
      (∑ j, ptVirtualGap D v u j * π j) + (∑ i, (D.input i o * v i - τ) * Q i) +
        (∑ r, (D.output r o * u r - τ) * P r) := by
  have hgap_sum : (∑ j, ptVirtualGap D v u j * π j) =
      (∑ i, v i * ∑ j, D.input i j * π j) - ∑ r, u r * ∑ j, D.output r j * π j := by
    simp only [ptVirtualGap_def, pvInput_def, pvOutput_def, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm (f := fun j i ↦ v i * (D.input i j * π j)),
      Finset.sum_comm (f := fun j r ↦ u r * (D.output r j * π j))]
  have hin : (∑ i, v i * ∑ j, D.input i j * π j) =
      pvInput D v o - ∑ i, D.input i o * v i * Q i := by
    rw [pvInput_def, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := hD.input_eq i
    rw [show (∑ j, D.input i j * π j) = D.input i o - Q i * D.input i o by linarith]; ring
  have hout : (∑ r, u r * ∑ j, D.output r j * π j) =
      pvOutput D u o + ∑ r, D.output r o * u r * P r := by
    rw [pvOutput_def, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr := hD.output_eq r
    rw [show (∑ j, D.output r j * π j) = D.output r o + P r * D.output r o by linarith]; ring
  have hQ : (∑ i, (D.input i o * v i - τ) * Q i) =
      (∑ i, D.input i o * v i * Q i) - ∑ i, Q i * τ := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hP_sum : (∑ r, (D.output r o * u r - τ) * P r) =
      (∑ r, D.output r o * u r * P r) - ∑ r, P r * τ := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hgap_sum, hin, hout, hQ, hP_sum, ptVirtualGap_def, tapObj_def]; ring
/-- Weak LP duality for the PT model: every PT dual feasible `(π, Q, P)` and PT primal feasible
`(v, u)` satisfy `tapObj τ Q P ≤ ptVirtualGap D v u o`. -/
theorem pt_weak_duality (hD : IsPTDualFeasible D o π Q P) (hP : IsPTPrimalFeasible D o τ v u) :
    tapObj τ Q P ≤ ptVirtualGap D v u o := by
  have hgap := pt_duality_gap_eq hD τ v u
  have h1 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
    mul_nonneg (hP.gap_nonneg j) (hD.pi_nonneg j)
  have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
    mul_nonneg (sub_nonneg.mpr (hP.input_ge i)) (hD.q_nonneg i)
  have h3 := Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦
    mul_nonneg (sub_nonneg.mpr (hP.output_ge r)) (hD.p_nonneg r)
  linarith
/-- Complementary slackness characterization for the PT model: for PT dual feasible `(π, Q, P)` and
PT primal feasible `(v, u)`, zero duality gap `tapObj τ Q P = ptVirtualGap D v u o` holds if and
only if all DMU intensity-gap products and all input/output virtual-price slack products vanish. -/
theorem pt_complementary_slackness_iff (hD : IsPTDualFeasible D o π Q P)
    (hP : IsPTPrimalFeasible D o τ v u) :
    tapObj τ Q P = ptVirtualGap D v u o ↔
      (∀ j, ptVirtualGap D v u j * π j = 0) ∧
        (∀ i, (D.input i o * v i - τ) * Q i = 0) ∧
        (∀ r, (D.output r o * u r - τ) * P r = 0) := by
  have h1t := fun j ↦ mul_nonneg (hP.gap_nonneg j) (hD.pi_nonneg j)
  have h2t := fun i ↦ mul_nonneg (sub_nonneg.mpr (hP.input_ge i)) (hD.q_nonneg i)
  have h3t := fun r ↦ mul_nonneg (sub_nonneg.mpr (hP.output_ge r)) (hD.p_nonneg r)
  have h1 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ h1t j
  have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ h2t i
  have h3 := Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ h3t r
  rw [show (tapObj τ Q P = ptVirtualGap D v u o) ↔ ptVirtualGap D v u o - tapObj τ Q P = 0 from
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    pt_duality_gap_eq hD τ v u, add_assoc, add_eq_zero_iff_of_nonneg h1 (add_nonneg h2 h3),
    add_eq_zero_iff_of_nonneg h2 h3, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ h1t j,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ h2t i,
    Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ h3t r]
  simp only [Finset.mem_univ, forall_true_left]
/-- Zero-gap certificate for PT primal optimality: if `(v, u)` is PT primal feasible and matches the
TAP objective of a PT dual feasible `(π, Q, P)`, then `(v, u)` is PT primal optimal. -/
theorem pt_primalOptimal_of_eq (hP : IsPTPrimalFeasible D o τ v u)
    (hD : IsPTDualFeasible D o π Q P) (heq : tapObj τ Q P = ptVirtualGap D v u o) :
    IsPTPrimalOptimal D o τ v u :=
  isPTPrimalOptimal_iff.mpr ⟨hP, fun _ _ hP' ↦ heq.symm.trans_le (pt_weak_duality hD hP')⟩
/-- Zero-gap certificate for PT dual optimality: if `(π, Q, P)` is PT dual feasible and matches the
virtual gap of a PT primal feasible `(v, u)`, then `(π, Q, P)` is PT dual optimal. -/
theorem pt_dualOptimal_of_eq (hD : IsPTDualFeasible D o π Q P)
    (hP : IsPTPrimalFeasible D o τ v u) (heq : tapObj τ Q P = ptVirtualGap D v u o) :
    IsPTDualOptimal D o τ π Q P :=
  isPTDualOptimal_iff.mpr ⟨hD, fun _ _ _ hD' ↦ (pt_weak_duality hD' hP).trans_eq heq.symm⟩
end DualityGapAndCS

end PTWeakDualityAndCS

/-! ### 2. PT Existence and Unconditional Strong Duality -/

section PTExistenceAndStrongDuality

@[simp, grind =] theorem tapObj_zero_right {I R : Type*} [Fintype I] [Fintype R] (τ : ℝ) :
    tapObj τ (0 : I → ℝ) (0 : R → ℝ) = 0 := by simp [tapObj_def]

section SelfFeasible
variable {I R J : Type*} [Fintype J] [DecidableEq J]

/-- Self-evaluation intensity `(Pi.single o 1, 0, 0)` is always PT dual feasible at DMU `o` with
zero input and output adjustments. -/
theorem ptDual_self_feasible (D : DecisionMatrix I R J) (o : J) :
    IsPTDualFeasible D o (Pi.single o 1) 0 0 := by
  rw [isPTDualFeasible_iff]
  refine ⟨fun i ↦ by simp [Pi.single_apply], fun r ↦ by simp [Pi.single_apply],
    fun j ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  rw [Pi.single_apply]; split_ifs <;> norm_num
end SelfFeasible

section DualBounds
variable {I R J : Type*} [Fintype J] {D : DecisionMatrix I R J} {o : J}
  {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
/-- Every PT dual feasible input adjustment ratio satisfies `Q i ≤ 1`. -/
theorem IsPTDualFeasible.q_le_one (hD : IsPTDualFeasible D o π Q P) (i : I) : Q i ≤ 1 := by
  have hsum := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
    mul_nonneg (D.input_nonneg i j) (hD.pi_nonneg j)
  have hi := hD.input_eq i
  exact le_of_mul_le_mul_right (show Q i * D.input i o ≤ 1 * D.input i o by linarith)
    (D.input_pos i o)
/-- Every PT dual feasible intensity `π j` is bounded above by `D.input i o / D.input i j` for any
input index `i`. -/
theorem IsPTDualFeasible.pi_le (hD : IsPTDualFeasible D o π Q P) (i : I) (j : J) :
    π j ≤ D.input i o / D.input i j := by
  have hsingle := Finset.single_le_sum
    (fun j' _ ↦ mul_nonneg (D.input_nonneg i j') (hD.pi_nonneg j')) (Finset.mem_univ j)
  have hq := mul_nonneg (hD.q_nonneg i) (D.input_nonneg i o)
  have hi := hD.input_eq i
  exact (le_div_iff₀ (D.input_pos i j)).mpr (by linarith [mul_comm (D.input i j) (π j)])
/-- Every PT dual feasible output adjustment ratio `P r` is bounded above by
`(∑ j, D.output r j * π j) / D.output r o`. -/
theorem IsPTDualFeasible.p_le (hD : IsPTDualFeasible D o π Q P) (r : R) :
    P r ≤ (∑ j, D.output r j * π j) / D.output r o := by
  have hr := hD.output_eq r
  exact (le_div_iff₀ (D.output_pos r o)).mpr (by linarith [D.output_pos r o])
end DualBounds

section BoundedTAP
variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]
/-- Explicit coordinatewise upper bound on `tapObj τ Q P` for any PT dual feasible `(π, Q, P)` at
`0 ≤ τ`, given a reference input index `i₀ : I`. -/
theorem ptDual_tapObj_le {D : DecisionMatrix I R J} {o : J} {τ : ℝ}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} (hD : IsPTDualFeasible D o π Q P) (hτ : 0 ≤ τ)
    (i₀ : I) :
    tapObj τ Q P ≤ τ * ((Fintype.card I : ℝ) +
      ∑ r, (∑ j, D.output r j * (D.input i₀ o / D.input i₀ j)) / D.output r o) := by
  rw [tapObj_eq_mul_sum]
  refine mul_le_mul_of_nonneg_left (add_le_add
    ((Finset.sum_le_sum fun i _ ↦ hD.q_le_one i).trans_eq (by simp)) ?_) hτ
  exact Finset.sum_le_sum fun r _ ↦ (hD.p_le r).trans <| div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hD.pi_le i₀ j) (D.output_nonneg r j))
    (D.output_nonneg r o)
/-- When `[Nonempty I]` and `0 ≤ τ`, the PT dual objective `tapObj τ Q P` is uniformly bounded above
across all PT dual feasible triples `(π, Q, P)`. -/
theorem ptDual_bounded [Nonempty I] (D : DecisionMatrix I R J) (o : J) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ M : ℝ, ∀ π Q P, IsPTDualFeasible D o π Q P → tapObj τ Q P ≤ M :=
  let ⟨i₀⟩ := ‹Nonempty I›
  ⟨_, fun _ _ _ hD ↦ ptDual_tapObj_le hD hτ i₀⟩
end BoundedTAP

section LPBridge
variable {I R J : Type*} [Fintype I] [Fintype R]
private def ptLPMatrix [DecidableEq I] [DecidableEq R] (D : DecisionMatrix I R J) (o : J) :
    Matrix (J ⊕ (I ⊕ R)) (I ⊕ R) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | .inl j, .inl i => D.input i j
    | .inl j, .inr r => -D.output r j
    | .inr (.inl i'), .inl i => if i = i' then D.input i o else 0
    | .inr (.inl _), .inr _ => 0
    | .inr (.inr _), .inl _ => 0
    | .inr (.inr r'), .inr r => if r = r' then D.output r o else 0
private def ptLPRHS (τ : ℝ) : J ⊕ (I ⊕ R) → ℝ := Sum.elim 0 (Sum.elim (fun _ ↦ τ) (fun _ ↦ τ))
private def ptLPCost (D : DecisionMatrix I R J) (o : J) : I ⊕ R → ℝ :=
  Sum.elim (fun i ↦ D.input i o) (fun r ↦ -D.output r o)
private lemma ptLPMatrix_mulVec_inl [DecidableEq I] [DecidableEq R]
    (D : DecisionMatrix I R J) (o : J) (x : I ⊕ R → ℝ) (j : J) :
    (ptLPMatrix D o *ᵥ x) (.inl j) = ptVirtualGap D (x ∘ Sum.inl) (x ∘ Sum.inr) j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ptLPMatrix, Matrix.of_apply,
    ptVirtualGap_def, pvInput_def, pvOutput_def, Function.comp_apply, neg_mul,
    Finset.sum_neg_distrib]
  rw [← sub_eq_add_neg]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma isUnrestrictedIneqPrimalFeasible_ptLP_iff [DecidableEq I] [DecidableEq R]
    {D : DecisionMatrix I R J} {o : J} {τ : ℝ} {x : I ⊕ R → ℝ} :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible (ptLPMatrix D o) (ptLPRHS τ) x ↔
      IsPTPrimalFeasible D o τ (x ∘ Sum.inl) (x ∘ Sum.inr) := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, isPTPrimalFeasible_iff,
    Sum.forall, Sum.forall]
  simp only [ptLPRHS, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ptLPMatrix_mulVec_inl,
    Function.comp_apply]
  refine and_congr_right fun _ ↦ and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun r ↦ ?_)
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ptLPMatrix]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ptLPMatrix]
private lemma ptLPCost_dotProduct (D : DecisionMatrix I R J) (o : J) (x : I ⊕ R → ℝ) :
    ptLPCost D o ⬝ᵥ x = ptVirtualGap D (x ∘ Sum.inl) (x ∘ Sum.inr) o := by
  simp only [dotProduct, Fintype.sum_sum_type, ptLPCost, Sum.elim_inl, Sum.elim_inr,
    ptVirtualGap_def, pvInput_def, pvOutput_def, Function.comp_apply, neg_mul,
    Finset.sum_neg_distrib]
  rw [← sub_eq_add_neg]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma isUnrestrictedIneqPrimalOptimal_ptLP_iff [DecidableEq I] [DecidableEq R]
    {D : DecisionMatrix I R J} {o : J} {τ : ℝ} {x : I ⊕ R → ℝ} :
    LinearProgramming.IsUnrestrictedIneqPrimalOptimal (ptLPMatrix D o) (ptLPRHS τ)
        (ptLPCost D o) x ↔
      IsPTPrimalOptimal D o τ (x ∘ Sum.inl) (x ∘ Sum.inr) := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalOptimal_iff, isPTPrimalOptimal_iff,
    isUnrestrictedIneqPrimalFeasible_ptLP_iff]
  refine and_congr_right fun _ ↦ ⟨fun h v' u' h' ↦ ?_, fun h x' hx' ↦ ?_⟩
  · have hle := h (Sum.elim v' u') (isUnrestrictedIneqPrimalFeasible_ptLP_iff.mpr h')
    rw [ptLPCost_dotProduct, ptLPCost_dotProduct] at hle; exact hle
  · rw [ptLPCost_dotProduct, ptLPCost_dotProduct]
    exact h (x' ∘ Sum.inl) (x' ∘ Sum.inr) (isUnrestrictedIneqPrimalFeasible_ptLP_iff.mp hx')

/-- Existence of a PT primal feasible pair `(v, u)` at any DMU `o` and goal price `τ : ℝ` whenever
`[Nonempty I]` and `[Finite J]` hold. -/
theorem exists_ptPrimalFeasible [Finite J] [Nonempty I] (D : DecisionMatrix I R J) (o : J)
    (τ : ℝ) :
    ∃ v u, IsPTPrimalFeasible D o τ v u := by
  let _ : Fintype J := Fintype.ofFinite J
  obtain ⟨i₀⟩ := ‹Nonempty I›
  let u₀ : R → ℝ := fun r ↦ max 0 (τ / D.output r o)
  let M : ℝ := ∑ j : J, pvOutput D u₀ j / D.input i₀ j
  let v₀ : I → ℝ := fun i ↦ max (max 0 (τ / D.input i o)) M
  refine ⟨v₀, u₀, isPTPrimalFeasible_iff.mpr ⟨fun j ↦ ?_, fun i ↦ ?_, fun r ↦ ?_⟩⟩
  · have hu_nn : ∀ r, 0 ≤ u₀ r := fun _ ↦ le_max_left 0 _
    have hM : pvOutput D u₀ j / D.input i₀ j ≤ M := Finset.single_le_sum
      (fun j' _ ↦ div_nonneg (pvOutput_nonneg hu_nn j') (D.input_nonneg i₀ j')) (Finset.mem_univ j)
    have hv_nn : ∀ i, 0 ≤ v₀ i := fun i ↦ (le_max_left 0 (τ / D.input i o)).trans (le_max_left _ M)
    have hle1 : pvOutput D u₀ j ≤ v₀ i₀ * D.input i₀ j := by
      rw [← div_mul_cancel₀ (pvOutput D u₀ j) (D.input_ne_zero i₀ j)]
      exact mul_le_mul_of_nonneg_right (hM.trans (le_max_right _ M)) (D.input_nonneg i₀ j)
    have hle2 : v₀ i₀ * D.input i₀ j ≤ pvInput D v₀ j := by
      rw [pvInput_def]
      exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (hv_nn i) (D.input_nonneg i j))
        (Finset.mem_univ i₀)
    rw [ptVirtualGap_def]; linarith
  · have hmul := mul_le_mul_of_nonneg_left
      ((le_max_right 0 (τ / D.input i o)).trans (le_max_left _ M)) (D.input_nonneg i o)
    rwa [mul_div_cancel₀ _ (D.input_ne_zero i o)] at hmul
  · have hmul := mul_le_mul_of_nonneg_left (le_max_right 0 (τ / D.output r o)) (D.output_nonneg r o)
    rwa [mul_div_cancel₀ _ (D.output_ne_zero r o)] at hmul

variable [Fintype J]
private lemma ptLPMatrix_transpose_mulVec_inl [DecidableEq I] [DecidableEq R]
    (D : DecisionMatrix I R J) (o : J) (y : J ⊕ (I ⊕ R) → ℝ) (i : I) :
    ((ptLPMatrix D o)ᵀ *ᵥ y) (.inl i) =
      (∑ j, D.input i j * y (.inl j)) + y (.inr (.inl i)) * D.input i o := by
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fintype.sum_sum_type, ptLPMatrix,
    Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const_zero, add_zero, mul_comm (D.input i o)]
private lemma ptLPMatrix_transpose_mulVec_inr [DecidableEq I] [DecidableEq R]
    (D : DecisionMatrix I R J) (o : J) (y : J ⊕ (I ⊕ R) → ℝ) (r : R) :
    ((ptLPMatrix D o)ᵀ *ᵥ y) (.inr r) =
      -(∑ j, D.output r j * y (.inl j)) + y (.inr (.inr r)) * D.output r o := by
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fintype.sum_sum_type, ptLPMatrix,
    Matrix.of_apply, neg_mul, Finset.sum_neg_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, zero_add, mul_comm (D.output r o)]
private lemma isUnrestrictedIneqDualFeasible_ptLP_iff [DecidableEq I] [DecidableEq R]
    {D : DecisionMatrix I R J} {o : J} {y : J ⊕ (I ⊕ R) → ℝ} :
    LinearProgramming.IsUnrestrictedIneqDualFeasible (ptLPMatrix D o) (ptLPCost D o) y ↔
      IsPTDualFeasible D o (y ∘ Sum.inl) (y ∘ Sum.inr ∘ Sum.inl) (y ∘ Sum.inr ∘ Sum.inr) := by
  rw [LinearProgramming.isUnrestrictedIneqDualFeasible_iff, isPTDualFeasible_iff,
    funext_iff, Sum.forall, Sum.forall, Sum.forall]
  simp only [ptLPMatrix_transpose_mulVec_inl, ptLPMatrix_transpose_mulVec_inr,
    ptLPCost, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  tauto
private lemma ptLPRHS_dotProduct (τ : ℝ) (y : J ⊕ (I ⊕ R) → ℝ) :
    ptLPRHS τ ⬝ᵥ y = tapObj τ (y ∘ Sum.inr ∘ Sum.inl) (y ∘ Sum.inr ∘ Sum.inr) := by
  simp only [dotProduct, Fintype.sum_sum_type, ptLPRHS, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, tapObj_def, Function.comp_apply]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma isUnrestrictedIneqDualOptimal_ptLP_iff [DecidableEq I] [DecidableEq R]
    {D : DecisionMatrix I R J} {o : J} {τ : ℝ} {y : J ⊕ (I ⊕ R) → ℝ} :
    LinearProgramming.IsUnrestrictedIneqDualOptimal (ptLPMatrix D o) (ptLPRHS τ)
        (ptLPCost D o) y ↔
      IsPTDualOptimal D o τ (y ∘ Sum.inl) (y ∘ Sum.inr ∘ Sum.inl) (y ∘ Sum.inr ∘ Sum.inr) := by
  rw [LinearProgramming.isUnrestrictedIneqDualOptimal_iff, isPTDualOptimal_iff,
    isUnrestrictedIneqDualFeasible_ptLP_iff]
  refine and_congr_right fun _ ↦ ⟨fun h π' Q' P' h' ↦ ?_, fun h y' hy' ↦ ?_⟩
  · have hle := h (Sum.elim π' (Sum.elim Q' P')) (isUnrestrictedIneqDualFeasible_ptLP_iff.mpr h')
    rw [ptLPRHS_dotProduct, ptLPRHS_dotProduct] at hle; exact hle
  · rw [ptLPRHS_dotProduct, ptLPRHS_dotProduct]
    exact h (y' ∘ Sum.inl) (y' ∘ Sum.inr ∘ Sum.inl) (y' ∘ Sum.inr ∘ Sum.inr)
      (isUnrestrictedIneqDualFeasible_ptLP_iff.mp hy')
/-- Every PT primal optimal solution `(v, u)` admits a PT dual optimal solution `(π, Q, P)` with
zero duality gap `tapObj τ Q P = ptVirtualGap D v u o`. -/
theorem exists_ptDualOptimal_of_ptPrimalOptimal {D : DecisionMatrix I R J} {o : J} {τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} (hP : IsPTPrimalOptimal D o τ v u) :
    ∃ π Q P, IsPTDualOptimal D o τ π Q P ∧ tapObj τ Q P = ptVirtualGap D v u o := by
  classical
  obtain ⟨y, hy, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal
      (x := Sum.elim v u) (isUnrestrictedIneqPrimalOptimal_ptLP_iff.mpr hP)
  rw [ptLPRHS_dotProduct, ptLPCost_dotProduct] at hEq
  exact ⟨y ∘ Sum.inl, y ∘ Sum.inr ∘ Sum.inl, y ∘ Sum.inr ∘ Sum.inr,
    isUnrestrictedIneqDualOptimal_ptLP_iff.mp hy, hEq⟩
/-- Every PT dual optimal solution `(π, Q, P)` admits a PT primal optimal solution `(v, u)` with
zero duality gap `ptVirtualGap D v u o = tapObj τ Q P`. -/
theorem exists_ptPrimalOptimal_of_ptDualOptimal {D : DecisionMatrix I R J} {o : J} {τ : ℝ}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} (hD : IsPTDualOptimal D o τ π Q P) :
    ∃ v u, IsPTPrimalOptimal D o τ v u ∧ ptVirtualGap D v u o = tapObj τ Q P := by
  classical
  obtain ⟨x, hx, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_of_isUnrestrictedIneqDualOptimal
      (y := Sum.elim π (Sum.elim Q P)) (isUnrestrictedIneqDualOptimal_ptLP_iff.mpr hD)
  rw [ptLPCost_dotProduct, ptLPRHS_dotProduct] at hEq
  exact ⟨x ∘ Sum.inl, x ∘ Sum.inr, isUnrestrictedIneqPrimalOptimal_ptLP_iff.mp hx, hEq⟩
/-- Strong LP duality equality for the PT model: for any PT primal optimal `(v, u)` and any PT dual
optimal `(π, Q, P)` at goal price `τ`, `ptVirtualGap D v u o = tapObj τ Q P`. -/
theorem pt_strong_duality_eq {D : DecisionMatrix I R J} {o : J} {τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsPTPrimalOptimal D o τ v u) (hD : IsPTDualOptimal D o τ π Q P) :
    ptVirtualGap D v u o = tapObj τ Q P := by
  obtain ⟨π', Q', P', hD', hEq⟩ := exists_ptDualOptimal_of_ptPrimalOptimal hP
  exact le_antisymm (hEq.symm.trans_le (hD.le_tapObj hD'.feasible))
    (pt_weak_duality hD.feasible hP.feasible)
/-- Every active reference peer `j ∈ refPeerSet π` of an optimal PT pair `(v, u)` and `(π, Q, P)`
has zero virtual gap `ptVirtualGap D v u j = 0` and therefore lies on the Efficiency Equator. -/
theorem ptVirtualGap_eq_zero_of_mem_refPeerSet {D : DecisionMatrix I R J} {o j : J} {τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsPTPrimalOptimal D o τ v u) (hD : IsPTDualOptimal D o τ π Q P)
    (hj : j ∈ refPeerSet π) : ptVirtualGap D v u j = 0 := by
  obtain ⟨hcs_j, -, -⟩ :=
    (pt_complementary_slackness_iff hD.feasible hP.feasible).mp (pt_strong_duality_eq hP hD).symm
  exact (mul_eq_zero.mp (hcs_j j)).resolve_right (mem_refPeerSet_iff.mp hj).ne'
/-- Unconditional strong LP duality and simultaneous primal-dual attainment for the PT model: for
any decision matrix `D` with `[Nonempty I]`, any evaluated DMU `o`, and any goal price `τ`, both
the PT primal and PT dual programs attain optimal solutions with equal objective values. -/
theorem exists_ptPrimalOptimal_and_ptDualOptimal [Nonempty I] (D : DecisionMatrix I R J) (o : J)
    (τ : ℝ) :
    ∃ v u π Q P, IsPTPrimalOptimal D o τ v u ∧ IsPTDualOptimal D o τ π Q P ∧
      ptVirtualGap D v u o = tapObj τ Q P := by
  classical
  obtain ⟨v₀, u₀, hP₀⟩ := exists_ptPrimalFeasible D o τ
  obtain ⟨x, y, hx, hy, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible
      (A := ptLPMatrix D o) (b := ptLPRHS τ) (c := ptLPCost D o)
      ⟨Sum.elim v₀ u₀, isUnrestrictedIneqPrimalFeasible_ptLP_iff.mpr hP₀⟩
      ⟨Sum.elim (Pi.single o 1) (Sum.elim 0 0),
        isUnrestrictedIneqDualFeasible_ptLP_iff.mpr (ptDual_self_feasible D o)⟩
  rw [ptLPCost_dotProduct, ptLPRHS_dotProduct] at hEq
  exact ⟨x ∘ Sum.inl, x ∘ Sum.inr, y ∘ Sum.inl, y ∘ Sum.inr ∘ Sum.inl, y ∘ Sum.inr ∘ Sum.inr,
    isUnrestrictedIneqPrimalOptimal_ptLP_iff.mp hx,
    isUnrestrictedIneqDualOptimal_ptLP_iff.mp hy, hEq⟩
end LPBridge

end PTExistenceAndStrongDuality

/-! ### 3. Step I to Step II Normalization and Pure Technical Efficiency Bounds -/

section PTStepIIAndEfficiency

section PVPositivity
variable {I R J : Type*}
/-- Strict positivity of `pvInput D v j` at any DMU `j` when `[Nonempty I]` and `v` is strictly
positive coordinatewise. -/
theorem pvInput_pos_of_pos [Fintype I] [Nonempty I] (D : DecisionMatrix I R J) {v : I → ℝ}
    (hv : ∀ i, 0 < v i) (j : J) : 0 < pvInput D v j := by
  rw [pvInput_def]
  exact Finset.sum_pos (fun i _ ↦ mul_pos (hv i) (D.input_pos i j)) Finset.univ_nonempty
/-- Strict positivity of `pvOutput D u j` at any DMU `j` when `[Nonempty R]` and `u` is strictly
positive coordinatewise. -/
theorem pvOutput_pos_of_pos [Fintype R] [Nonempty R] (D : DecisionMatrix I R J) {u : R → ℝ}
    (hu : ∀ r, 0 < u r) (j : J) : 0 < pvOutput D u j := by
  rw [pvOutput_def]
  exact Finset.sum_pos (fun r _ ↦ mul_pos (hu r) (D.output_pos r j)) Finset.univ_nonempty
variable [Fintype I] [Fintype R]
/-- Strict positivity of `pvInput D v o` for any PT primal feasible `(v, u)` at `0 < τ` when
`[Nonempty I]` holds. -/
theorem pvInput_pos_of_ptPrimalFeasible [Nonempty I] {D : DecisionMatrix I R J} {o : J} {τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} (hτ : 0 < τ) (hP : IsPTPrimalFeasible D o τ v u) :
    0 < pvInput D v o := pvInput_pos_of_pos D (hP.v_pos hτ) o
/-- Strict positivity of `pvOutput D u o` for any PT primal feasible `(v, u)` at `0 < τ` when
`[Nonempty R]` holds. -/
theorem pvOutput_pos_of_ptPrimalFeasible [Nonempty R] {D : DecisionMatrix I R J} {o : J} {τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} (hτ : 0 < τ) (hP : IsPTPrimalFeasible D o τ v u) :
    0 < pvOutput D u o := pvOutput_pos_of_pos D (hP.u_pos hτ) o
end PVPositivity

section StepIIDefs
variable {I R J : Type*} [Fintype I]
/-- Dimensionless Step-II normalization scale `1 / pvInput D v o` ensuring unit pure virtual input
at DMU `o`. -/
noncomputable def ptGoalScale (D : DecisionMatrix I R J) (v : I → ℝ) (o : J) : ℝ :=
  1 / pvInput D v o
theorem ptGoalScale_def (D : DecisionMatrix I R J) (v : I → ℝ) (o : J) :
    ptGoalScale D v o = 1 / pvInput D v o := rfl
/-- Step-II unified goal price `ptGoalScale D v o` obtained by scaling the Step-I goal price `1`. -/
noncomputable def ptStepIIGoalPrice (D : DecisionMatrix I R J) (v : I → ℝ) (o : J) : ℝ :=
  ptGoalScale D v o
theorem ptStepIIGoalPrice_def (D : DecisionMatrix I R J) (v : I → ℝ) (o : J) :
    ptStepIIGoalPrice D v o = ptGoalScale D v o := rfl
/-- Step-II normalized input virtual unit price vector `ptGoalScale D v o • v`. -/
noncomputable def ptStepIIV (D : DecisionMatrix I R J) (v : I → ℝ) (o : J) : I → ℝ :=
  ptGoalScale D v o • v
theorem ptStepIIV_def (D : DecisionMatrix I R J) (v : I → ℝ) (o : J) :
    ptStepIIV D v o = ptGoalScale D v o • v := rfl
@[simp, grind =] theorem ptStepIIV_apply (D : DecisionMatrix I R J) (v : I → ℝ) (o : J) (i : I) :
    ptStepIIV D v o i = ptGoalScale D v o * v i := rfl
/-- Step-II normalized output virtual unit price vector `ptGoalScale D v o • u`. -/
noncomputable def ptStepIIU (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ) (o : J) : R → ℝ :=
  ptGoalScale D v o • u
theorem ptStepIIU_def (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ) (o : J) :
    ptStepIIU D v u o = ptGoalScale D v o • u := rfl
@[simp, grind =] theorem ptStepIIU_apply (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ)
    (o : J) (r : R) : ptStepIIU D v u o r = ptGoalScale D v o * u r := rfl
@[simp, grind =] theorem pvInput_ptStepIIV (D : DecisionMatrix I R J) (v : I → ℝ) (o j : J) :
    pvInput D (ptStepIIV D v o) j = ptGoalScale D v o * pvInput D v j := by
  rw [ptStepIIV_def, pvInput_smul]
@[simp, grind =] theorem pvOutput_ptStepIIU [Fintype R] (D : DecisionMatrix I R J) (v : I → ℝ)
    (u : R → ℝ) (o j : J) :
    pvOutput D (ptStepIIU D v u o) j = ptGoalScale D v o * pvOutput D u j := by
  rw [ptStepIIU_def, pvOutput_smul]
@[simp, grind =] theorem ptVirtualGap_ptStepII [Fintype R] (D : DecisionMatrix I R J) (v : I → ℝ)
    (u : R → ℝ) (o j : J) :
    ptVirtualGap D (ptStepIIV D v o) (ptStepIIU D v u o) j =
      ptGoalScale D v o * ptVirtualGap D v u j := by
  rw [ptStepIIV_def, ptStepIIU_def, ptVirtualGap_smul]
end StepIIDefs

section ScalingAndStepII
variable {I R J : Type*} [Fintype I] [Fintype R] {D : DecisionMatrix I R J} {o : J}
/-- Positive scalar homogeneity of PT primal feasibility: for `0 < t`, `(t • v, t • u)` is PT
primal feasible at `t * τ` if and only if `(v, u)` is PT primal feasible at `τ`. -/
theorem isPTPrimalFeasible_smul_iff {t τ : ℝ} (ht : 0 < t) {v : I → ℝ} {u : R → ℝ} :
    IsPTPrimalFeasible D o (t * τ) (t • v) (t • u) ↔ IsPTPrimalFeasible D o τ v u := by
  simp only [isPTPrimalFeasible_iff, ptVirtualGap_smul, Pi.smul_apply, smul_eq_mul,
    mul_nonneg_iff_of_pos_left ht]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact forall_congr' fun i ↦ by
      rw [← mul_assoc, mul_comm (D.input i o) t, mul_assoc, mul_le_mul_iff_right₀ ht]
  · exact forall_congr' fun r ↦ by
      rw [← mul_assoc, mul_comm (D.output r o) t, mul_assoc, mul_le_mul_iff_right₀ ht]
/-- Positive scalar homogeneity of PT primal optimality: for `0 < t`, `(t • v, t • u)` is PT primal
optimal at `t * τ` if and only if `(v, u)` is PT primal optimal at `τ`. -/
theorem isPTPrimalOptimal_smul_iff {t τ : ℝ} (ht : 0 < t) {v : I → ℝ} {u : R → ℝ} :
    IsPTPrimalOptimal D o (t * τ) (t • v) (t • u) ↔ IsPTPrimalOptimal D o τ v u := by
  rw [isPTPrimalOptimal_iff, isPTPrimalOptimal_iff, isPTPrimalFeasible_smul_iff ht]
  refine and_congr_right fun _ ↦ ⟨fun h v' u' h' ↦ ?_, fun h v' u' h' ↦ ?_⟩
  · have hle := h (t • v') (t • u') ((isPTPrimalFeasible_smul_iff ht).mpr h')
    rw [ptVirtualGap_smul, ptVirtualGap_smul] at hle; exact le_of_mul_le_mul_left hle ht
  · have hinv : IsPTPrimalFeasible D o τ (t⁻¹ • v') (t⁻¹ • u') := by
      rw [← isPTPrimalFeasible_smul_iff ht, smul_smul, smul_smul, mul_inv_cancel₀ ht.ne',
        one_smul, one_smul]
      exact h'
    have hle := mul_le_mul_of_nonneg_left (h (t⁻¹ • v') (t⁻¹ • u') hinv) ht.le
    rwa [← ptVirtualGap_smul, ← ptVirtualGap_smul, smul_smul, smul_smul, mul_inv_cancel₀ ht.ne',
      one_smul, one_smul] at hle
/-- Scale invariance of `ptEfficiency` under nonzero rescaling of `(v, u)`. -/
theorem ptEfficiency_smul {v : I → ℝ} {u : R → ℝ} {t : ℝ} (ht : t ≠ 0) :
    ptEfficiency D (t • v) (t • u) o = ptEfficiency D v u o := by
  rw [ptEfficiency_def, ptEfficiency_def, pvOutput_smul, pvInput_smul, mul_div_mul_left _ _ ht]
/-- Scale invariance of `ptInefficiency` under nonzero rescaling of `(v, u)`. -/
theorem ptInefficiency_smul {v : I → ℝ} {u : R → ℝ} {t : ℝ} (ht : t ≠ 0) :
    ptInefficiency D (t • v) (t • u) o = ptInefficiency D v u o := by
  rw [ptInefficiency_def, ptInefficiency_def, ptVirtualGap_smul, pvInput_smul,
    mul_div_mul_left _ _ ht]
/-- Invariance of PT dual optimality across any two strictly positive goal prices `τ₁, τ₂ > 0`. -/
theorem isPTDualOptimal_iff_of_pos [Fintype J] {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} :
    IsPTDualOptimal D o τ₁ π Q P ↔ IsPTDualOptimal D o τ₂ π Q P := by
  simp only [isPTDualOptimal_iff, tapObj_eq_mul_sum, mul_le_mul_iff_right₀ hτ₁,
    mul_le_mul_iff_right₀ hτ₂]
/-- Step-I to Step-II PT primal optimality normalization: if `(v, u)` is Step-I (`τ = 1`) PT primal
optimal under `[Nonempty I] [Nonempty R]`, then `(ptStepIIV D v o, ptStepIIU D v u o)` is Step-II
(`τ = ptStepIIGoalPrice D v o`) PT primal optimal with `pvInput = 1`, `0 < pvOutput ≤ 1`, and
`0 ≤ ptVirtualGap < 1`. -/
theorem pt_stepII_primalOptimal [Nonempty I] [Nonempty R] {v : I → ℝ} {u : R → ℝ}
    (hP : IsPTPrimalOptimal D o 1 v u) :
    0 < ptGoalScale D v o ∧
      IsPTPrimalOptimal D o (ptStepIIGoalPrice D v o) (ptStepIIV D v o) (ptStepIIU D v u o) ∧
      pvInput D (ptStepIIV D v o) o = 1 ∧
      0 < pvOutput D (ptStepIIU D v u o) o ∧ pvOutput D (ptStepIIU D v u o) o ≤ 1 ∧
      0 ≤ ptVirtualGap D (ptStepIIV D v o) (ptStepIIU D v u o) o ∧
      ptVirtualGap D (ptStepIIV D v o) (ptStepIIU D v u o) o < 1 := by
  have hα : 0 < pvInput D v o := pvInput_pos_of_ptPrimalFeasible zero_lt_one hP.feasible
  have hβ : 0 < pvOutput D u o := pvOutput_pos_of_ptPrimalFeasible zero_lt_one hP.feasible
  have ht : 0 < ptGoalScale D v o := by rw [ptGoalScale_def]; exact div_pos one_pos hα
  have hOpt :
      IsPTPrimalOptimal D o (ptStepIIGoalPrice D v o) (ptStepIIV D v o) (ptStepIIU D v u o) := by
    rw [ptStepIIGoalPrice_def, ptStepIIV_def, ptStepIIU_def]
    nth_rw 1 [← mul_one (ptGoalScale D v o)]; exact (isPTPrimalOptimal_smul_iff ht).mpr hP
  have hpv_one : pvInput D (ptStepIIV D v o) o = 1 := by
    rw [pvInput_ptStepIIV, ptGoalScale_def, one_div_mul_cancel hα.ne']
  have hpv_out_pos : 0 < pvOutput D (ptStepIIU D v u o) o := by
    rw [pvOutput_ptStepIIU]; exact mul_pos ht hβ
  have hgap_nn := hOpt.feasible.gap_nonneg o
  refine ⟨ht, hOpt, hpv_one, hpv_out_pos, ?_, hgap_nn, ?_⟩
  · rw [ptVirtualGap_def, hpv_one] at hgap_nn; linarith
  · rw [ptVirtualGap_def, hpv_one]; linarith
/-- Step-I to Step-II PT dual optimality preservation: any Step-I (`τ = 1`) PT dual optimal
`(π, Q, P)` remains Step-II PT dual optimal at `ptStepIIGoalPrice D v o` with scaled TAP objective
`ptGoalScale D v o * tapObj 1 Q P`. -/
theorem pt_stepII_dualOptimal [Nonempty I] [Fintype J] {v : I → ℝ} {u : R → ℝ}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsPTPrimalFeasible D o 1 v u) (hD : IsPTDualOptimal D o 1 π Q P) :
    IsPTDualOptimal D o (ptStepIIGoalPrice D v o) π Q P ∧
      tapObj (ptStepIIGoalPrice D v o) Q P = ptGoalScale D v o * tapObj 1 Q P := by
  have ht : 0 < ptGoalScale D v o := by
    rw [ptGoalScale_def]; exact div_pos one_pos (pvInput_pos_of_ptPrimalFeasible zero_lt_one hP)
  refine ⟨(isPTDualOptimal_iff_of_pos zero_lt_one ht).mp hD, ?_⟩
  rw [ptStepIIGoalPrice_def, ← mul_one (ptGoalScale D v o), tapObj_smul, mul_one]
/-- Pure technical efficiency and inefficiency bounds (Condition C1): for any `[Nonempty I]`
`[Nonempty R]`, `0 < τ`, and PT primal feasible `(v, u)`, `0 < ptEfficiency D v u o ≤ 1`,
`0 ≤ ptInefficiency D v u o < 1`, and `ptEfficiency D v u o + ptInefficiency D v u o = 1`. -/
theorem pt_efficiency_bounds [Nonempty I] [Nonempty R] {τ : ℝ} {v : I → ℝ} {u : R → ℝ}
    (hτ : 0 < τ) (hP : IsPTPrimalFeasible D o τ v u) :
    0 < ptEfficiency D v u o ∧ ptEfficiency D v u o ≤ 1 ∧
      0 ≤ ptInefficiency D v u o ∧ ptInefficiency D v u o < 1 ∧
      ptEfficiency D v u o + ptInefficiency D v u o = 1 := by
  have hα := pvInput_pos_of_ptPrimalFeasible hτ hP
  have hβ := pvOutput_pos_of_ptPrimalFeasible hτ hP
  have hgap := hP.gap_nonneg o
  refine ⟨?_, ?_, ?_, ?_, ptEfficiency_add_ptInefficiency hα.ne'⟩
  · rw [ptEfficiency_def]; exact div_pos hβ hα
  · rw [ptEfficiency_def]; exact (div_le_one hα).mpr (by rw [ptVirtualGap_def] at hgap; linarith)
  · rw [ptInefficiency_def]; exact div_nonneg hgap hα.le
  · rw [ptInefficiency_def]; exact (div_lt_one hα).mpr (by rw [ptVirtualGap_def]; linarith)
/-- Step-II PT efficiency and inefficiency bounds: for Step-I PT primal optimal `(v, u)`, the
Step-II normalized solution `(ptStepIIV D v o, ptStepIIU D v u o)` preserves the Step-I efficiency
score, equates `ptEfficiency` with `pvOutput` and `ptInefficiency` with `ptVirtualGap`, and
satisfies `0 < E★ ≤ 1`, `0 ≤ F★ < 1`, and `E★ + F★ = 1`. -/
theorem pt_stepII_efficiency_bounds [Nonempty I] [Nonempty R] {v : I → ℝ} {u : R → ℝ}
    (hP : IsPTPrimalOptimal D o 1 v u) :
    let v' := ptStepIIV D v o
    let u' := ptStepIIU D v u o
    ptEfficiency D v' u' o = ptEfficiency D v u o ∧
      ptEfficiency D v' u' o = pvOutput D u' o ∧
      ptInefficiency D v' u' o = ptVirtualGap D v' u' o ∧
      0 < ptEfficiency D v' u' o ∧ ptEfficiency D v' u' o ≤ 1 ∧
      0 ≤ ptInefficiency D v' u' o ∧ ptInefficiency D v' u' o < 1 ∧
      ptEfficiency D v' u' o + ptInefficiency D v' u' o = 1 := by
  obtain ⟨ht, hOpt, hpv_one, -, -, -, -⟩ := pt_stepII_primalOptimal hP
  refine ⟨by rw [ptStepIIV_def, ptStepIIU_def, ptEfficiency_smul ht.ne'],
    by rw [ptEfficiency_def, hpv_one, div_one], by rw [ptInefficiency_def, hpv_one, div_one],
    pt_efficiency_bounds ht hOpt.feasible⟩
end ScalingAndStepII

end PTStepIIAndEfficiency

/-! ### 4. Benchmarks, Efficiency Equator, RTvS, and Adjusted Unit Efficiency -/

section PTBenchmarksAndAdjustedEfficiency

section BenchmarkProperties
variable {I R J : Type*} [Fintype J] {D : DecisionMatrix I R J} {o : J}
  {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
/-- Each PT benchmark input `ptBenchmarkInput D o Q i` equals the intensity-weighted peer input
combination `peerSumInput D π i`. -/
theorem ptBenchmarkInput_eq_peerSum (hD : IsPTDualFeasible D o π Q P) (i : I) :
    ptBenchmarkInput D o Q i = peerSumInput D π i := by
  have hi := hD.input_eq i; rw [ptBenchmarkInput_def, peerSumInput_def]; linarith
/-- Each PT benchmark output `ptBenchmarkOutput D o P r` equals the intensity-weighted peer output
combination `peerSumOutput D π r`. -/
theorem ptBenchmarkOutput_eq_peerSum (hD : IsPTDualFeasible D o π Q P) (r : R) :
    ptBenchmarkOutput D o P r = peerSumOutput D π r := by
  have hr := hD.output_eq r; rw [ptBenchmarkOutput_def, peerSumOutput_def]; linarith
/-- Strict positivity of every PT benchmark output `ptBenchmarkOutput D o P r` for any PT dual
feasible `(π, Q, P)`. -/
theorem ptBenchmarkOutput_pos (hD : IsPTDualFeasible D o π Q P) (r : R) :
    0 < ptBenchmarkOutput D o P r := by
  rw [ptBenchmarkOutput_def]; exact mul_pos (D.output_pos r o) (by linarith [hD.p_nonneg r])
/-- When `[Nonempty R]`, every PT dual feasible intensity vector `π` has at least one strictly
positive peer intensity (`(refPeerSet π).Nonempty`). -/
theorem refPeerSet_nonempty_of_ptDualFeasible [Nonempty R] (hD : IsPTDualFeasible D o π Q P) :
    (refPeerSet π).Nonempty := by
  obtain ⟨r₀⟩ := ‹Nonempty R›
  have hpos : 0 < peerSumOutput D π r₀ :=
    (ptBenchmarkOutput_eq_peerSum hD r₀).symm ▸ ptBenchmarkOutput_pos hD r₀
  rw [peerSumOutput_def] at hpos
  by_contra hEmpty
  have hzero : ∀ j, π j = 0 := fun j ↦
    le_antisymm (not_lt.mp fun hj ↦ hEmpty ⟨j, mem_refPeerSet_iff.mpr hj⟩) (hD.pi_nonneg j)
  have hsum_zero : (∑ j, D.output r₀ j * π j) = 0 := by simp [hzero]
  linarith
/-- When `[Nonempty R]`, the first SIC scalar `firstSICScalar π = ∑ j, π j` is strictly positive for
every PT dual feasible `(π, Q, P)`. -/
theorem firstSICScalar_pos_of_ptDualFeasible [Nonempty R] (hD : IsPTDualFeasible D o π Q P) :
    0 < firstSICScalar π := by
  obtain ⟨j₀, hj₀⟩ := refPeerSet_nonempty_of_ptDualFeasible hD
  rw [mem_refPeerSet_iff] at hj₀; rw [firstSICScalar_def]
  exact lt_of_lt_of_le hj₀ (Finset.single_le_sum (fun j _ ↦ hD.pi_nonneg j) (Finset.mem_univ j₀))
/-- When `[Nonempty R]`, every PT benchmark input `ptBenchmarkInput D o Q i` is strictly positive
for any PT dual feasible `(π, Q, P)`. -/
theorem ptBenchmarkInput_pos [Nonempty R] (hD : IsPTDualFeasible D o π Q P) (i : I) :
    0 < ptBenchmarkInput D o Q i := by
  obtain ⟨j₀, hj₀⟩ := refPeerSet_nonempty_of_ptDualFeasible hD
  rw [mem_refPeerSet_iff] at hj₀; rw [ptBenchmarkInput_eq_peerSum hD i, peerSumInput_def]
  exact lt_of_lt_of_le (mul_pos (D.input_pos i j₀) hj₀)
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (D.input_nonneg i j) (hD.pi_nonneg j))
      (Finset.mem_univ j₀))
/-- Restricting the intensity sum to the active reference peer set `{j | 0 < π j}` equals
`firstSICScalar π` whenever `π` is nonnegative. -/
theorem sum_refPeerSet_eq_firstSICScalar [DecidablePred (· ∈ refPeerSet π)]
    (hπ : ∀ j, 0 ≤ π j) :
    (∑ j ∈ Finset.univ.filter (· ∈ refPeerSet π), π j) = firstSICScalar π := by
  rw [firstSICScalar_def]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_refPeerSet_iff, not_lt] at hj
  exact le_antisymm hj (hπ j)
end BenchmarkProperties

section VirtualTechSetAndRTvS
variable {I R J : Type*} [Fintype I] [Fintype R]
/-- PT virtual technology set `{ (pvInput D v j, pvOutput D u j) | j : J }` in the virtual
input-output plane. -/
def ptVirtualTechSet (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ) : Set (ℝ × ℝ) :=
  Set.range fun j ↦ (pvInput D v j, pvOutput D u j)
theorem ptVirtualTechSet_def (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ) :
    ptVirtualTechSet D v u = Set.range fun j ↦ (pvInput D v j, pvOutput D u j) := rfl
@[simp, grind =] theorem mem_ptVirtualTechSet_iff {D : DecisionMatrix I R J} {v : I → ℝ}
    {u : R → ℝ} {p : ℝ × ℝ} :
    p ∈ ptVirtualTechSet D v u ↔ ∃ j, (pvInput D v j, pvOutput D u j) = p := .rfl
/-- PT return-to-virtual-scale (RTvS) ratio
`((∑ r, ptBenchmarkOutput D o P r * u r) / pvOutput D u o) /
  ((∑ i, ptBenchmarkInput D o Q i * v i) / pvInput D v o)`. -/
noncomputable def ptRTvS (D : DecisionMatrix I R J) (o : J) (Q : I → ℝ) (P : R → ℝ)
    (v : I → ℝ) (u : R → ℝ) : ℝ :=
  ((∑ r, ptBenchmarkOutput D o P r * u r) / pvOutput D u o) /
    ((∑ i, ptBenchmarkInput D o Q i * v i) / pvInput D v o)
theorem ptRTvS_def (D : DecisionMatrix I R J) (o : J) (Q : I → ℝ) (P : R → ℝ)
    (v : I → ℝ) (u : R → ℝ) :
    ptRTvS D o Q P v u = ((∑ r, ptBenchmarkOutput D o P r * u r) / pvOutput D u o) /
      ((∑ i, ptBenchmarkInput D o Q i * v i) / pvInput D v o) := rfl
variable [Fintype J]
/-- For any PT primal optimal `(v, u)` and PT dual optimal `(π, Q, P)`, the benchmark virtual input
equals the benchmark virtual output (`∑ i, x̂_i v_i = ∑ r, ŷ_r u_r`), placing the PT benchmark on
the Efficiency Equator. -/
theorem pt_benchmark_virtual_scales_eq {D : DecisionMatrix I R J} {o : J} {τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsPTPrimalOptimal D o τ v u) (hD : IsPTDualOptimal D o τ π Q P) :
    (∑ i, ptBenchmarkInput D o Q i * v i) = ∑ r, ptBenchmarkOutput D o P r * u r := by
  obtain ⟨hcs_j, -, -⟩ :=
    (pt_complementary_slackness_iff hD.feasible hP.feasible).mp (pt_strong_duality_eq hP hD).symm
  have hin : (∑ i, ptBenchmarkInput D o Q i * v i) = ∑ j, pvInput D v j * π j := by
    simp only [ptBenchmarkInput_eq_peerSum hD.feasible, peerSumInput_def, pvInput_def,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hout : (∑ r, ptBenchmarkOutput D o P r * u r) = ∑ j, pvOutput D u j * π j := by
    simp only [ptBenchmarkOutput_eq_peerSum hD.feasible, peerSumOutput_def, pvOutput_def,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  have hdiff : (∑ j, pvInput D v j * π j) - (∑ j, pvOutput D u j * π j) = 0 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := hcs_j j; rwa [ptVirtualGap_def, sub_mul] at hj
  linarith
/-- For any PT primal optimal `(v, u)` and PT dual optimal `(π, Q, P)` at `0 < τ` under
`[Nonempty I] [Nonempty R]`, the PT return-to-virtual-scale equals the reciprocal of `ptEfficiency`:
`ptRTvS D o Q P v u = (ptEfficiency D v u o)⁻¹`. -/
theorem ptRTvS_eq_inv_ptEfficiency [Nonempty I] [Nonempty R] {D : DecisionMatrix I R J} {o : J}
    {τ : ℝ} {v : I → ℝ} {u : R → ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hτ : 0 < τ) (hP : IsPTPrimalOptimal D o τ v u) (hD : IsPTDualOptimal D o τ π Q P) :
    ptRTvS D o Q P v u = (ptEfficiency D v u o)⁻¹ := by
  have hα := (pvInput_pos_of_ptPrimalFeasible hτ hP.feasible).ne'
  have hβ := (pvOutput_pos_of_ptPrimalFeasible hτ hP.feasible).ne'
  have hbh := (Finset.sum_pos
      (fun r _ ↦ mul_pos (ptBenchmarkOutput_pos hD.feasible r) (hP.feasible.u_pos hτ r))
      Finset.univ_nonempty).ne'
  rw [ptRTvS_def, pt_benchmark_virtual_scales_eq hP hD, ptEfficiency_def, inv_div]
  field_simp
end VirtualTechSetAndRTvS

section AdjustedUnitEfficiency
variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J] [DecidableEq J]

/-- Adjusted PT unit efficiency (Condition C2): replacing DMU `o` in `D` with its PT benchmark
`(ptBenchmarkInput D o Q, ptBenchmarkOutput D o P)` obtained from an optimal PT primal-dual pair at
`0 < τ` produces an adjusted decision matrix `D_adj` in which, for every `0 < τ'`, every PT dual
optimal solution at `o` has `tapObj τ' Q' P' = 0` and every PT primal optimal solution at `o` has
zero virtual gap, zero PT inefficiency, and unit PT efficiency `ptEfficiency D_adj v' u' o = 1`. -/
theorem pt_adjusted_efficiency_eq_one [Nonempty I] [Nonempty R]
    {D : DecisionMatrix I R J} {o : J} {τ τ' : ℝ}
    {v : I → ℝ} {u : R → ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hτ : 0 < τ) (hP : IsPTPrimalOptimal D o τ v u) (hD : IsPTDualOptimal D o τ π Q P)
    (hτ' : 0 < τ') :
    let D_adj := D.replaceDMU o (ptBenchmarkInput D o Q) (ptBenchmarkOutput D o P)
      (ptBenchmarkInput_pos hD.feasible) (ptBenchmarkOutput_pos hD.feasible)
    (∀ π' Q' P', IsPTDualOptimal D_adj o τ' π' Q' P' → tapObj τ' Q' P' = 0) ∧
      (∀ v' u', IsPTPrimalOptimal D_adj o τ' v' u' →
        ptVirtualGap D_adj v' u' o = 0 ∧
          ptInefficiency D_adj v' u' o = 0 ∧ ptEfficiency D_adj v' u' o = 1) := by
  intro D_adj
  have hx_pos : ∀ i, 0 < D_adj.input i o * v i :=
    fun i ↦ mul_pos (D_adj.input_pos i o) (hP.feasible.v_pos hτ i)
  have hy_pos : ∀ r, 0 < D_adj.output r o * u r :=
    fun r ↦ mul_pos (D_adj.output_pos r o) (hP.feasible.u_pos hτ r)
  let t : ℝ := 1 + (∑ i, τ' / (D_adj.input i o * v i)) + ∑ r, τ' / (D_adj.output r o * u r)
  have hsum_i := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ div_nonneg hτ'.le (hx_pos i).le
  have hsum_r := Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ div_nonneg hτ'.le (hy_pos r).le
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have hgap_adj_zero : ptVirtualGap D_adj v u o = 0 := by
    simp only [ptVirtualGap_def, pvInput_def, pvOutput_def, D_adj,
      DecisionMatrix.replaceDMU_input_self, DecisionMatrix.replaceDMU_output_self,
      mul_comm (v _) _, mul_comm (u _) _, pt_benchmark_virtual_scales_eq hP hD, sub_self]
  have hfeas_scaled : IsPTPrimalFeasible D_adj o τ' (t • v) (t • u) := by
    rw [isPTPrimalFeasible_iff]
    refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun r ↦ ?_⟩
    · rw [ptVirtualGap_smul]
      by_cases hj : j = o
      · rw [hj, hgap_adj_zero, mul_zero]
      · have hsame : ptVirtualGap D_adj v u j = ptVirtualGap D v u j := by
          simp only [ptVirtualGap_def, pvInput_def, pvOutput_def, D_adj,
            DecisionMatrix.replaceDMU_input_ne _ _ _ _ _ _ _ hj,
            DecisionMatrix.replaceDMU_output_ne _ _ _ _ _ _ _ hj]
        rw [hsame]; exact mul_nonneg ht_pos.le (hP.feasible.gap_nonneg j)
    · have hsingle := Finset.single_le_sum
        (fun i' _ ↦ div_nonneg hτ'.le (hx_pos i').le) (Finset.mem_univ i)
      have hmul := mul_le_mul_of_nonneg_right
        (show τ' / (D_adj.input i o * v i) ≤ t by dsimp only [t]; linarith) (hx_pos i).le
      rw [div_mul_cancel₀ _ (hx_pos i).ne'] at hmul
      simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm t (D_adj.input i o) (v i)] using hmul
    · have hsingle := Finset.single_le_sum
        (fun r' _ ↦ div_nonneg hτ'.le (hy_pos r').le) (Finset.mem_univ r)
      have hmul := mul_le_mul_of_nonneg_right
        (show τ' / (D_adj.output r o * u r) ≤ t by dsimp only [t]; linarith) (hy_pos r).le
      rw [div_mul_cancel₀ _ (hy_pos r).ne'] at hmul
      simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm t (D_adj.output r o) (u r)] using hmul
  have hscaled_gap : ptVirtualGap D_adj (t • v) (t • u) o = 0 := by
    rw [ptVirtualGap_smul, hgap_adj_zero, mul_zero]
  refine ⟨fun π' Q' P' hD' ↦ ?_, fun v' u' hP' ↦ ?_⟩
  · exact le_antisymm ((pt_weak_duality hD'.feasible hfeas_scaled).trans_eq hscaled_gap)
      (tapObj_nonneg hτ'.le hD'.feasible.q_nonneg hD'.feasible.p_nonneg)
  · have hgap0 : ptVirtualGap D_adj v' u' o = 0 :=
      le_antisymm ((hP'.le_gap hfeas_scaled).trans_eq hscaled_gap) (hP'.feasible.gap_nonneg o)
    have hpv_pos := pvInput_pos_of_ptPrimalFeasible hτ' hP'.feasible
    have hineff0 : ptInefficiency D_adj v' u' o = 0 := by rw [ptInefficiency_def, hgap0, zero_div]
    have hsum := ptEfficiency_add_ptInefficiency (u := u') hpv_pos.ne'
    exact ⟨hgap0, hineff0, by linarith⟩
end AdjustedUnitEfficiency

end PTBenchmarksAndAdjustedEfficiency

/-! ### 5. CRS Additive DEA Equivalence -/

section CRSAdditiveDEAEquivalence

section EnvelopmentEquiv
variable {I R J : Type*} [Fintype J]
/-- Explicit bijection between CRS Additive DEA envelopment feasible solutions `(lam, sx, sy)` at
DMU `o` and PT dual feasible solutions `(π, Q, P)` at DMU `o`, dividing and multiplying input/output
slacks by `(D.input i o, D.output r o)`. -/
noncomputable def crsAdditiveDEAEquivPTDual (D : DecisionMatrix I R J) (o : J) :
    {p : (J → ℝ) × (I → ℝ) × (R → ℝ) // IsCRSAdditiveDEAFeasible D o p.1 p.2.1 p.2.2} ≃
      {p : (J → ℝ) × (I → ℝ) × (R → ℝ) // IsPTDualFeasible D o p.1 p.2.1 p.2.2} where
  toFun p := ⟨(p.1.1, fun i ↦ p.1.2.1 i / D.input i o, fun r ↦ p.1.2.2 r / D.output r o), by
    obtain ⟨⟨lam, sx, sy⟩, h⟩ := p
    rw [isCRSAdditiveDEAFeasible_iff] at h; rw [isPTDualFeasible_iff]
    refine ⟨fun i ↦ ?_, fun r ↦ ?_, h.2.2.1,
      fun i ↦ div_nonneg (h.2.2.2.1 i) (D.input_nonneg i o),
      fun r ↦ div_nonneg (h.2.2.2.2 r) (D.output_nonneg r o)⟩
    · rw [div_mul_cancel₀ _ (D.input_ne_zero i o)]; exact h.1 i
    · rw [div_mul_cancel₀ _ (D.output_ne_zero r o)]; exact h.2.1 r⟩
  invFun p := ⟨(p.1.1, fun i ↦ p.1.2.1 i * D.input i o, fun r ↦ p.1.2.2 r * D.output r o), by
    obtain ⟨⟨π, Q, P⟩, h⟩ := p
    rw [isPTDualFeasible_iff] at h; rw [isCRSAdditiveDEAFeasible_iff]
    exact ⟨h.1, h.2.1, h.2.2.1, fun i ↦ mul_nonneg (h.2.2.2.1 i) (D.input_nonneg i o),
      fun r ↦ mul_nonneg (h.2.2.2.2 r) (D.output_nonneg r o)⟩⟩
  left_inv p := by
    ext j
    exacts [rfl, div_mul_cancel₀ _ (D.input_ne_zero j o), div_mul_cancel₀ _ (D.output_ne_zero j o)]
  right_inv p := by
    ext j
    exacts [rfl, mul_div_cancel_right₀ _ (D.input_ne_zero j o),
      mul_div_cancel_right₀ _ (D.output_ne_zero j o)]
theorem crsAdditiveDEAEquivPTDual_def (D : DecisionMatrix I R J) (o : J)
    (p : {p : (J → ℝ) × (I → ℝ) × (R → ℝ) // IsCRSAdditiveDEAFeasible D o p.1 p.2.1 p.2.2}) :
    (crsAdditiveDEAEquivPTDual D o p).1 =
      (p.1.1, fun i ↦ p.1.2.1 i / D.input i o, fun r ↦ p.1.2.2 r / D.output r o) := rfl
@[simp, grind =] theorem crsAdditiveDEAEquivPTDual_coe (D : DecisionMatrix I R J) (o : J)
    (p : {p : (J → ℝ) × (I → ℝ) × (R → ℝ) // IsCRSAdditiveDEAFeasible D o p.1 p.2.1 p.2.2}) :
    (crsAdditiveDEAEquivPTDual D o p : (J → ℝ) × (I → ℝ) × (R → ℝ)) =
      (p.1.1, fun i ↦ p.1.2.1 i / D.input i o, fun r ↦ p.1.2.2 r / D.output r o) := rfl
@[simp, grind =] theorem crsAdditiveDEAEquivPTDual_symm_coe (D : DecisionMatrix I R J) (o : J)
    (p : {p : (J → ℝ) × (I → ℝ) × (R → ℝ) // IsPTDualFeasible D o p.1 p.2.1 p.2.2}) :
    ((crsAdditiveDEAEquivPTDual D o).symm p : (J → ℝ) × (I → ℝ) × (R → ℝ)) =
      (p.1.1, fun i ↦ p.1.2.1 i * D.input i o, fun r ↦ p.1.2.2 r * D.output r o) := rfl
/-- Exact equivalence between PT dual feasibility/objective/optimality at goal price `τ` and CRS
Additive DEA envelopment feasibility/objective/optimality with slacks `sx i = Q i * D.input i o`,
`sy r = P r * D.output r o`, and goal weights `bx i = τ / D.input i o`,
`by_ r = τ / D.output r o`. -/
theorem crsAdditiveDEA_equiv_ptDual [Fintype I] [Fintype R] (D : DecisionMatrix I R J) (o : J)
    (τ : ℝ) (π : J → ℝ) (Q : I → ℝ) (P : R → ℝ) :
    let sx : I → ℝ := fun i ↦ Q i * D.input i o
    let sy : R → ℝ := fun r ↦ P r * D.output r o
    let bx : I → ℝ := fun i ↦ τ / D.input i o
    let by_ : R → ℝ := fun r ↦ τ / D.output r o
    (IsCRSAdditiveDEAFeasible D o π sx sy ↔ IsPTDualFeasible D o π Q P) ∧
      additiveDEAObj bx by_ sx sy = tapObj τ Q P ∧
      ((IsCRSAdditiveDEAFeasible D o π sx sy ∧
          ∀ lam' sx' sy', IsCRSAdditiveDEAFeasible D o lam' sx' sy' →
            additiveDEAObj bx by_ sx' sy' ≤ additiveDEAObj bx by_ sx sy) ↔
        IsPTDualOptimal D o τ π Q P) := by
  intro sx sy bx by_
  have hfeas_gen : ∀ (lam' : J → ℝ) (Q' : I → ℝ) (P' : R → ℝ),
      IsCRSAdditiveDEAFeasible D o lam' (fun i ↦ Q' i * D.input i o)
        (fun r ↦ P' r * D.output r o) ↔ IsPTDualFeasible D o lam' Q' P' := fun _ _ _ ↦ by
    rw [isCRSAdditiveDEAFeasible_iff, isPTDualFeasible_iff]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr (forall_congr' fun i ↦ mul_nonneg_iff_of_pos_right (D.input_pos i o))
        (forall_congr' fun r ↦ mul_nonneg_iff_of_pos_right (D.output_pos r o))
  have hobj_gen : ∀ (Q' : I → ℝ) (P' : R → ℝ),
      additiveDEAObj bx by_ (fun i ↦ Q' i * D.input i o) (fun r ↦ P' r * D.output r o) =
        tapObj τ Q' P' := fun Q' P' ↦ by
    rw [additiveDEAObj_def, tapObj_def]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [bx]; rw [mul_assoc, mul_div_cancel₀ _ (D.input_ne_zero i o)]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [by_]; rw [mul_assoc, mul_div_cancel₀ _ (D.output_ne_zero r o)]
  refine ⟨hfeas_gen π Q P, hobj_gen Q P, ?_⟩
  rw [isPTDualOptimal_iff, hfeas_gen π Q P, hobj_gen Q P]
  refine and_congr_right fun _ ↦ ⟨fun h π' Q' P' h' ↦ ?_, fun h lam' sx' sy' h' ↦ ?_⟩
  · rw [← hobj_gen Q' P']; exact h π' _ _ ((hfeas_gen π' Q' P').mpr h')
  · let Q' : I → ℝ := fun i ↦ sx' i / D.input i o
    let P' : R → ℝ := fun r ↦ sy' r / D.output r o
    have hsx' : (fun i ↦ Q' i * D.input i o) = sx' :=
      funext fun i ↦ div_mul_cancel₀ _ (D.input_ne_zero i o)
    have hsy' : (fun r ↦ P' r * D.output r o) = sy' :=
      funext fun r ↦ div_mul_cancel₀ _ (D.output_ne_zero r o)
    rw [← hsx', ← hsy', hobj_gen Q' P']
    exact h lam' Q' P' ((hfeas_gen lam' Q' P').mp (by rwa [hsx', hsy']))
end EnvelopmentEquiv

section MultiplierEquiv
variable {I R J : Type*} [Fintype I] [Fintype R]
/-- Explicit bijection between CRS Additive DEA multiplier feasible pairs `(v, u)` with goal weights
`(τ / D.input i o, τ / D.output r o)` and PT primal feasible pairs `(v, u)` at DMU `o` and goal
price `τ`. -/
def crsAdditiveDEAMultiplierEquivPTPrimal (D : DecisionMatrix I R J) (o : J) (τ : ℝ) :
    {p : (I → ℝ) × (R → ℝ) //
        IsCRSAdditiveDEAMultiplierFeasible D (fun i ↦ τ / D.input i o)
          (fun r ↦ τ / D.output r o) p.1 p.2} ≃
      {p : (I → ℝ) × (R → ℝ) // IsPTPrimalFeasible D o τ p.1 p.2} where
  toFun p := ⟨p.1, by
    have h := p.2; rw [isCRSAdditiveDEAMultiplierFeasible_iff] at h; rw [isPTPrimalFeasible_iff]
    refine ⟨fun j ↦ by rw [ptVirtualGap_def]; exact h.1 j, fun i ↦ ?_, fun r ↦ ?_⟩
    · have hi := mul_le_mul_of_nonneg_left (h.2.1 i) (D.input_nonneg i o)
      rwa [mul_div_cancel₀ _ (D.input_ne_zero i o)] at hi
    · have hr := mul_le_mul_of_nonneg_left (h.2.2 r) (D.output_nonneg r o)
      rwa [mul_div_cancel₀ _ (D.output_ne_zero r o)] at hr⟩
  invFun p := ⟨p.1, by
    have h := p.2; rw [isPTPrimalFeasible_iff] at h; rw [isCRSAdditiveDEAMultiplierFeasible_iff]
    refine ⟨fun j ↦ by rw [← ptVirtualGap_def]; exact h.1 j, fun i ↦ ?_, fun r ↦ ?_⟩
    · rw [div_le_iff₀ (D.input_pos i o), mul_comm]; exact h.2.1 i
    · rw [div_le_iff₀ (D.output_pos r o), mul_comm]; exact h.2.2 r⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem crsAdditiveDEAMultiplierEquivPTPrimal_def (D : DecisionMatrix I R J) (o : J) (τ : ℝ)
    (p : {p : (I → ℝ) × (R → ℝ) //
      IsCRSAdditiveDEAMultiplierFeasible D (fun i ↦ τ / D.input i o)
        (fun r ↦ τ / D.output r o) p.1 p.2}) :
    (crsAdditiveDEAMultiplierEquivPTPrimal D o τ p).1 = p.1 := rfl
@[simp, grind =] theorem crsAdditiveDEAMultiplierEquivPTPrimal_coe (D : DecisionMatrix I R J)
    (o : J) (τ : ℝ)
    (p : {p : (I → ℝ) × (R → ℝ) //
      IsCRSAdditiveDEAMultiplierFeasible D (fun i ↦ τ / D.input i o)
        (fun r ↦ τ / D.output r o) p.1 p.2}) :
    (crsAdditiveDEAMultiplierEquivPTPrimal D o τ p : (I → ℝ) × (R → ℝ)) = p.1 := rfl
@[simp, grind =] theorem crsAdditiveDEAMultiplierEquivPTPrimal_symm_coe (D : DecisionMatrix I R J)
    (o : J) (τ : ℝ) (p : {p : (I → ℝ) × (R → ℝ) // IsPTPrimalFeasible D o τ p.1 p.2}) :
    ((crsAdditiveDEAMultiplierEquivPTPrimal D o τ).symm p : (I → ℝ) × (R → ℝ)) = p.1 := rfl
/-- Exact equivalence between PT primal feasibility/objective/optimality at goal price `τ` and CRS
Additive DEA multiplier feasibility/objective/optimality with goal weights `bx i = τ / D.input i o`
and `by_ r = τ / D.output r o`. -/
theorem crsAdditiveDEAMultiplier_equiv_ptPrimal (D : DecisionMatrix I R J) (o : J) (τ : ℝ)
    (v : I → ℝ) (u : R → ℝ) :
    let bx : I → ℝ := fun i ↦ τ / D.input i o
    let by_ : R → ℝ := fun r ↦ τ / D.output r o
    (IsCRSAdditiveDEAMultiplierFeasible D bx by_ v u ↔ IsPTPrimalFeasible D o τ v u) ∧
      pvInput D v o - pvOutput D u o = ptVirtualGap D v u o ∧
      ((IsCRSAdditiveDEAMultiplierFeasible D bx by_ v u ∧
          ∀ v' u', IsCRSAdditiveDEAMultiplierFeasible D bx by_ v' u' →
            pvInput D v o - pvOutput D u o ≤ pvInput D v' o - pvOutput D u' o) ↔
        IsPTPrimalOptimal D o τ v u) := by
  intro bx by_
  have hfeas_gen : ∀ (v' : I → ℝ) (u' : R → ℝ),
      IsCRSAdditiveDEAMultiplierFeasible D bx by_ v' u' ↔ IsPTPrimalFeasible D o τ v' u' :=
    fun _ _ ↦ by
      rw [isCRSAdditiveDEAMultiplierFeasible_iff, isPTPrimalFeasible_iff]
      refine and_congr (forall_congr' fun j ↦ by rw [ptVirtualGap_def]) (and_congr ?_ ?_)
      · exact forall_congr' fun i ↦ by dsimp only [bx]; rw [div_le_iff₀ (D.input_pos i o), mul_comm]
      · exact forall_congr' fun r ↦ by
          dsimp only [by_]; rw [div_le_iff₀ (D.output_pos r o), mul_comm]
  refine ⟨hfeas_gen v u, (ptVirtualGap_def D v u o).symm, ?_⟩
  rw [isPTPrimalOptimal_iff, hfeas_gen v u]
  refine and_congr_right fun _ ↦ forall₂_congr fun v' u' ↦ ?_
  rw [hfeas_gen v' u', ptVirtualGap_def, ptVirtualGap_def]
end MultiplierEquiv
end CRSAdditiveDEAEquivalence
end Papers.arxiv_2406_06090.VirtualGapAnalysis
