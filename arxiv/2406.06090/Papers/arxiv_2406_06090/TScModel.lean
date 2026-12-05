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
# Virtual Gap Analysis (VGA): TSc Model, Post-Analysis, and VRS Additive DEA

Duality theory, normalization, efficiency bounds, benchmark adjustments, post-analysis geometry,
VRS Additive DEA equivalence, and statement-discrepancy counterexamples for the Technical and Scalar
Choice (TSc) VGA model from Liu and Shih (2024), `arXiv:2406.06090v1`.

## Main declarations

- **TSc duality & complementary slackness**: `tsc_duality_gap_eq`, `tsc_weak_duality`,
  `tsc_complementary_slackness_iff`, `tsc_primalOptimal_of_eq`, `tsc_dualOptimal_of_eq`,
  `tsc_price_pos`, `tsc_sic_cs`, `tsc_adjustment_cs_input`, `tsc_adjustment_cs_output`,
  `exists_tscPrimalOptimal_and_tscDualOptimal`, `tsc_strong_duality_eq`,
  `pos_of_isTScDualFeasible`, `avInput_pos_of_isTScFeasible`.
- **Normalization & efficiency**: `tscGoalScale`, `tsc_stepII_primalOptimal`,
  `tsc_stepII_dualOptimal`, `tsc_efficiency_bounds`, `tsc_efficiency_strict_bounds`,
  `tsc_stepII_efficiency_bounds`, `exists_tsc_neg_efficiency_counterexample`.
- **Benchmarks & adjusted efficiency**: `tscBenchmarkInput`, `tscBenchmarkOutput`,
  `tscBenchmarkInput_eq_sum`, `tscBenchmarkOutput_eq_sum`, `tscBenchmark_nonneg`,
  `tscBenchmark_pos`, `tsc_adjusted_target_zero_gap`,
  `tsc_adjusted_efficiency_eq_one`, `exists_tsc_adjusted_pos_gap_counterexample`.
- **Post-analysis & VRS Additive DEA**: `tscVirtualTechSet`, `tscBenchmarkAvInput`,
  `tscBenchmarkAvOutput`, `tscBenchmarkAvInput_eq_tscBenchmarkAvOutput`,
  `tscBenchmarkAvInput_pos_of_optimal`, `tscRTvS`,
  `tscRTvS_eq_inv_tscEfficiency`, `inputInterconnectionShare`, `outputInterconnectionShare`,
  `tscObj_eq_sum_interconnection`, `tscPointK`, `tscAnchorPoint`, `tscVectorAPToK`, `vecSlope`,
  `tsc_triangle_decomposition`, `literal_eq51_mismatch`, `vrsAdditiveDEA_equiv_tscDual_one`,
  `vrsAdditiveDEAMultiplier_equiv_tscPrimal_one`, `exists_vrsAdditiveDEA_optimal`.

## Source correspondence

`main.tex` (`arXiv:2406.06090v1`):
`\label{sec:2.3}`–`\label{sec:2.5}` (`Eq:17`–`Eq:40`, `Eq:42`, `Eq:44`, `Eq:46`–`Eq:53`,
`\label{thm:3}`, `\label{thm:4}`, `\label{thm:5}`) and `\label{appendix: AAAAA}` (`A.3`–`A.11`
with VRS).

## Formulation notes

- While `0 < avInput` holds unconditionally (`avInput_pos_of_isTScFeasible`), for `κ < 1` (even
  inside `(κ₂, κ₁)`) and `w > 0`, `avOutput` and `tscEfficiency` can be strictly negative
  (`exists_tsc_neg_efficiency_counterexample`), falsifying the bounds of `Eq:31`;
  `tsc_efficiency_bounds` and `tsc_stepII_efficiency_bounds` add the sole required sign guard
  `0 ≤ avOutput` (or `0 < avOutput`).
- Replacing DMU-`o` in-place by `(x̂, ŷ)` from `Eq:33` can leave a strictly positive adjusted TAP
  gap (`exists_tsc_adjusted_pos_gap_counterexample`) when `(1 - κ) * w < 0`; zero gap holds
  against the original peer matrix (`tsc_adjusted_target_zero_gap`) or in-place when
  `0 ≤ (1 - κ) * w` (`tsc_adjusted_efficiency_eq_one`).
- In `Eq:51`, the printed denominator `α_o^{c★} - [-(1 - γ_o) ω_o^{c★}]` adds instead of
  subtracts `(1 - γ_o) ω_o^{c★}` (`literal_eq51_mismatch`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2406_06090.VirtualGapAnalysis

/-! ### 1. TSc Weak Duality, Complementary Slackness, and Strong LP Duality -/

section TScDuality

section
variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]

/-- Exact TSc primal–dual objective gap identity in terms of virtual gaps and goal-price slacks. -/
theorem tsc_duality_gap_eq {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ} {v : I → ℝ}
    {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hD : IsTScDualFeasible D o κ π Q P) :
    tscObj D o κ v u w - tapObj τ Q P =
      (∑ j, tscVirtualGap D v u w j * π j) +
      (∑ i, (D.input i o * v i - τ) * Q i) +
      (∑ r, (D.output r o * u r - τ) * P r) := by
  have hIn : ∀ i, D.input i o * v i =
      (∑ j, v i * D.input i j * π j) + D.input i o * v i * Q i := fun i ↦ by
    have hm : ∀ j, v i * (D.input i j * π j) = v i * D.input i j * π j :=
      fun _ ↦ (mul_assoc _ _ _).symm
    calc D.input i o * v i = v i * ((∑ j, D.input i j * π j) + Q i * D.input i o) := by
          rw [hD.ptFeasible.input_eq i, mul_comm]
      _ = (∑ j, v i * D.input i j * π j) + D.input i o * v i * Q i := by
        rw [mul_add, Finset.mul_sum]; simp_rw [hm]; ring
  have hOut : ∀ r, -D.output r o * u r =
      -(∑ j, u r * D.output r j * π j) + D.output r o * u r * P r := fun r ↦ by
    have hm : ∀ j, u r * (D.output r j * π j) = u r * D.output r j * π j :=
      fun _ ↦ (mul_assoc _ _ _).symm
    calc -D.output r o * u r
        = u r * (-(∑ j, D.output r j * π j) + P r * D.output r o) := by
          rw [hD.ptFeasible.output_eq r]; ring
      _ = -(∑ j, u r * D.output r j * π j) + D.output r o * u r * P r := by
        rw [mul_add, mul_neg, Finset.mul_sum]; simp_rw [hm]; ring
  have hInSum : pvInput D v o =
      (∑ j, pvInput D v j * π j) + ∑ i, D.input i o * v i * Q i := by
    rw [pvInput_def, Finset.sum_congr rfl fun i _ ↦ (mul_comm (v i) _).trans (hIn i),
      Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pvInput_def, Finset.sum_mul]
  have hOutSum : -pvOutput D u o =
      -(∑ j, pvOutput D u j * π j) + ∑ r, D.output r o * u r * P r := by
    rw [pvOutput_def, ← Finset.sum_neg_distrib]
    have hneg : ∀ r, -(u r * D.output r o) = -D.output r o * u r := fun _ ↦ by ring
    simp_rw [hneg, hOut, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    congr 2; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pvOutput_def, Finset.sum_mul]
  have hW : κ * w = ∑ j, w * π j := by
    rw [← hD.sum_pi_eq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [tscObj_def, tapObj_def]
  calc pvInput D v o - pvOutput D u o + κ * w - ((∑ i, Q i * τ) + ∑ r, P r * τ)
      = pvInput D v o + (-pvOutput D u o) + κ * w - ((∑ i, τ * Q i) + ∑ r, τ * P r) := by
        simp_rw [mul_comm _ τ]; ring
    _ = ((∑ j, pvInput D v j * π j) - (∑ j, pvOutput D u j * π j) + ∑ j, w * π j) +
        ((∑ i, D.input i o * v i * Q i) - ∑ i, τ * Q i) +
        ((∑ r, D.output r o * u r * P r) - ∑ r, τ * P r) := by rw [hInSum, hOutSum, hW]; ring
    _ = (∑ j, tscVirtualGap D v u w j * π j) + (∑ i, (D.input i o * v i - τ) * Q i) +
        (∑ r, (D.output r o * u r - τ) * P r) := by
        simp_rw [tscVirtualGap_def, add_mul, sub_mul, Finset.sum_add_distrib,
          Finset.sum_sub_distrib]

/-- **TSc Weak LP Duality**: for any TSc dual feasible `(π, Q, P)` and primal feasible `(v, u, w)`,
`tapObj τ Q P ≤ tscObj D o κ v u w`. -/
theorem tsc_weak_duality {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ} {v : I → ℝ} {u : R → ℝ}
    {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hD : IsTScDualFeasible D o κ π Q P) (hP : IsTScPrimalFeasible D o τ v u w) :
    tapObj τ Q P ≤ tscObj D o κ v u w := by
  have hgap := tsc_duality_gap_eq (v := v) (u := u) (w := w) (τ := τ) hD
  have h1 : 0 ≤ ∑ j, tscVirtualGap D v u w j * π j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP.gap_nonneg j) (hD.ptFeasible.pi_nonneg j)
  have h2 : 0 ≤ ∑ i, (D.input i o * v i - τ) * Q i :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (sub_nonneg.mpr (hP.input_ge i)) (hD.ptFeasible.q_nonneg i)
  have h3 : 0 ≤ ∑ r, (D.output r o * u r - τ) * P r :=
    Finset.sum_nonneg fun r _ ↦
      mul_nonneg (sub_nonneg.mpr (hP.output_ge r)) (hD.ptFeasible.p_nonneg r)
  linarith

/-- **TSc Complementary Slackness**: feasible `(v, u, w)` and `(π, Q, P)` attain equal objective
values iff all virtual-gap and goal-price slack products vanish. -/
theorem tsc_complementary_slackness_iff {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hD : IsTScDualFeasible D o κ π Q P) (hP : IsTScPrimalFeasible D o τ v u w) :
    tscObj D o κ v u w = tapObj τ Q P ↔
      (∀ j, tscVirtualGap D v u w j * π j = 0) ∧
      (∀ i, (D.input i o * v i - τ) * Q i = 0) ∧
      (∀ r, (D.output r o * u r - τ) * P r = 0) := by
  have hgap := tsc_duality_gap_eq (v := v) (u := u) (w := w) (τ := τ) hD
  have h1 : ∀ j ∈ (Finset.univ : Finset J), 0 ≤ tscVirtualGap D v u w j * π j :=
    fun j _ ↦ mul_nonneg (hP.gap_nonneg j) (hD.ptFeasible.pi_nonneg j)
  have h2 : ∀ i ∈ (Finset.univ : Finset I), 0 ≤ (D.input i o * v i - τ) * Q i :=
    fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hP.input_ge i)) (hD.ptFeasible.q_nonneg i)
  have h3 : ∀ r ∈ (Finset.univ : Finset R), 0 ≤ (D.output r o * u r - τ) * P r :=
    fun r _ ↦ mul_nonneg (sub_nonneg.mpr (hP.output_ge r)) (hD.ptFeasible.p_nonneg r)
  have hs1 := Finset.sum_nonneg h1
  have hs2 := Finset.sum_nonneg h2
  have hs3 := Finset.sum_nonneg h3
  constructor
  · intro heq
    have hz1 : ∑ j, tscVirtualGap D v u w j * π j = 0 := by linarith
    have hz2 : ∑ i, (D.input i o * v i - τ) * Q i = 0 := by linarith
    have hz3 : ∑ r, (D.output r o * u r - τ) * P r = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg h1] at hz1
    rw [Finset.sum_eq_zero_iff_of_nonneg h2] at hz2
    rw [Finset.sum_eq_zero_iff_of_nonneg h3] at hz3
    exact ⟨fun j ↦ hz1 j (Finset.mem_univ j), fun i ↦ hz2 i (Finset.mem_univ i),
      fun r ↦ hz3 r (Finset.mem_univ r)⟩
  · rintro ⟨hz1, hz2, hz3⟩
    have hs1' : ∑ j, tscVirtualGap D v u w j * π j = 0 := Finset.sum_eq_zero fun j _ ↦ hz1 j
    have hs2' : ∑ i, (D.input i o * v i - τ) * Q i = 0 := Finset.sum_eq_zero fun i _ ↦ hz2 i
    have hs3' : ∑ r, (D.output r o * u r - τ) * P r = 0 := Finset.sum_eq_zero fun r _ ↦ hz3 r
    linarith

/-- Zero duality gap certifies TSc primal optimality. -/
theorem tsc_primalOptimal_of_eq {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsTScPrimalFeasible D o τ v u w) (hD : IsTScDualFeasible D o κ π Q P)
    (heq : tscObj D o κ v u w = tapObj τ Q P) :
    IsTScPrimalOptimal D o κ τ v u w :=
  isTScPrimalOptimal_iff.mpr ⟨hP, fun _ _ _ hP' ↦ heq.trans_le (tsc_weak_duality hD hP')⟩

/-- Zero duality gap certifies TSc dual optimality. -/
theorem tsc_dualOptimal_of_eq {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsTScPrimalFeasible D o τ v u w) (hD : IsTScDualFeasible D o κ π Q P)
    (heq : tscObj D o κ v u w = tapObj τ Q P) :
    IsTScDualOptimal D o κ τ π Q P :=
  isTScDualOptimal_iff.mpr ⟨hD, fun _ _ _ hD' ↦ (tsc_weak_duality hD' hP).trans_eq heq⟩
end

/-- Strict positivity of virtual unit prices `v > 0` and `u > 0` when `0 < τ`. -/
theorem tsc_price_pos {I R J : Type*} [Fintype I] [Fintype R] {D : DecisionMatrix I R J}
    {o : J} {τ : ℝ} {v : I → ℝ} {u : R → ℝ} {w : ℝ} (hτ : 0 < τ)
    (hP : IsTScPrimalFeasible D o τ v u w) :
    (∀ i, 0 < v i) ∧ (∀ r, 0 < u r) :=
  ⟨fun i ↦ by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (D.input_nonneg i o) hle, hP.input_ge i],
   fun r ↦ by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (D.output_nonneg r o) hle, hP.output_ge r]⟩

section
variable {I R J : Type*} [Fintype J]
/-- TSc SIC complementary slackness identity `((∑ j, π j) - κ) * w = 0`. -/
theorem tsc_sic_cs {D : DecisionMatrix I R J} {o : J} {κ : ℝ}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} (hD : IsTScDualFeasible D o κ π Q P) (w : ℝ) :
    ((∑ j, π j) - κ) * w = 0 := by rw [hD.sum_pi_eq, sub_self, zero_mul]

/-- TSc input-adjustment complementary slackness `((∑ j, x_{ij} π_j) - x_{io} (1 - Q_i)) * v_i = 0`.
-/
theorem tsc_adjustment_cs_input {D : DecisionMatrix I R J} {o : J} {κ : ℝ}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} (hD : IsTScDualFeasible D o κ π Q P) (v : I → ℝ)
    (i : I) : ((∑ j, D.input i j * π j) - D.input i o * (1 - Q i)) * v i = 0 := by
  rw [show (∑ j, D.input i j * π j) - D.input i o * (1 - Q i) = 0 by
    linarith [hD.ptFeasible.input_eq i], zero_mul]

/-- TSc output-adjustment complementary slackness
`((∑ j, y_{rj} π_j) - y_{ro} (1 + P_r)) * u_r = 0`. -/
theorem tsc_adjustment_cs_output {D : DecisionMatrix I R J} {o : J} {κ : ℝ}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} (hD : IsTScDualFeasible D o κ π Q P) (u : R → ℝ)
    (r : R) : ((∑ j, D.output r j * π j) - D.output r o * (1 + P r)) * u r = 0 := by
  rw [show (∑ j, D.output r j * π j) - D.output r o * (1 + P r) = 0 by
    linarith [hD.ptFeasible.output_eq r], zero_mul]
end

section
variable {I R J : Type*} [Fintype I] [Fintype R]

private noncomputable def tscLPMatrix [DecidableEq I] [DecidableEq R]
    (D : DecisionMatrix I R J) (o : J) : Matrix (J ⊕ (I ⊕ R)) (I ⊕ (R ⊕ Unit)) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | .inl j, .inl i => D.input i j | .inl j, .inr (.inl r) => -D.output r j
    | .inl _, .inr (.inr ()) => 1
    | .inr (.inl i), .inl i' => if i = i' then D.input i o else 0 | .inr (.inl _), .inr _ => 0
    | .inr (.inr r), .inr (.inl r') => if r = r' then D.output r o else 0 | .inr (.inr _), _ => 0

private def tscLPRHS (τ : ℝ) : J ⊕ (I ⊕ R) → ℝ
  | .inl _ => 0 | .inr (.inl _) => τ | .inr (.inr _) => τ

private def tscLPCost (D : DecisionMatrix I R J) (o : J) (κ : ℝ) : I ⊕ (R ⊕ Unit) → ℝ
  | .inl i => D.input i o | .inr (.inl r) => -D.output r o | .inr (.inr ()) => κ

private lemma tscLP_primalFeasible_iff [DecidableEq I] [DecidableEq R]
    {D : DecisionMatrix I R J} {o : J} {τ : ℝ} {v : I → ℝ} {u : R → ℝ} {w : ℝ} :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible (tscLPMatrix D o) (tscLPRHS (I := I)
      (R := R) (J := J) τ) (Sum.elim v (Sum.elim u (fun _ : Unit ↦ w))) ↔
      IsTScPrimalFeasible D o τ v u w := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, Sum.forall, Sum.forall]
  simp only [tscLPRHS, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Fintype.sum_unique, tscLPMatrix, Matrix.of_apply, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add]
  have hInRow : ∀ i : I, (∑ i', (if i = i' then D.input i o else 0) * v i') =
      D.input i o * v i := fun i ↦ by simp [ite_mul, Finset.sum_ite_eq]
  have hOutRow : ∀ r : R, (∑ r', (if r = r' then D.output r o else 0) * u r') =
      D.output r o * u r := fun r ↦ by simp [ite_mul, Finset.sum_ite_eq]
  have h1 : ∀ j, ∑ i, D.input i j * v i = ∑ i, v i * D.input i j :=
    fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 : ∀ j, ∑ r, -D.output r j * u r = -(∑ r, u r * D.output r j) := fun _ ↦ by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hInRow, hOutRow, h1, h2]
  exact ⟨fun ⟨hj, hi, hr⟩ ↦ isTScPrimalFeasible_iff.mpr
    ⟨fun j ↦ by rw [tscVirtualGap_def, pvInput_def, pvOutput_def]; linarith [hj j], hi, hr⟩,
    fun hP ↦ ⟨fun j ↦ by
      have hjj := hP.gap_nonneg j
      rw [tscVirtualGap_def, pvInput_def, pvOutput_def] at hjj; linarith,
      hP.input_ge, hP.output_ge⟩⟩

private lemma tscLP_primalObj_eq {D : DecisionMatrix I R J} {o : J} {κ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ} :
    tscLPCost D o κ ⬝ᵥ Sum.elim v (Sum.elim u (fun _ : Unit ↦ w)) = tscObj D o κ v u w := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_unique, tscLPCost]
  rw [tscObj_def, pvInput_def, pvOutput_def]
  have h1 : ∑ i, D.input i o * v i = ∑ i, v i * D.input i o :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 : ∑ r, -D.output r o * u r = -(∑ r, u r * D.output r o) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]; ring

private lemma exists_tscPrimalFeasible [Finite J] {D : DecisionMatrix I R J} (o : J) (τ : ℝ) :
    ∃ v u w, IsTScPrimalFeasible D o τ v u w := by
  let _ : Fintype J := Fintype.ofFinite J
  let v0 : I → ℝ := fun i ↦ τ / D.input i o
  let u0 : R → ℝ := fun r ↦ τ / D.output r o
  refine ⟨v0, u0, ∑ j, |pvInput D v0 j - pvOutput D u0 j|, isTScPrimalFeasible_iff.mpr
    ⟨fun j ↦ ?_, fun i ↦ (mul_div_cancel₀ _ (D.input_ne_zero i o)).ge,
     fun r ↦ (mul_div_cancel₀ _ (D.output_ne_zero r o)).ge⟩⟩
  rw [tscVirtualGap_def]
  linarith [(neg_le_abs _).trans (Finset.single_le_sum (f := fun j ↦ |pvInput D v0 j -
    pvOutput D u0 j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))]

variable [Fintype J]

private lemma tscLP_dualFeasible_iff [DecidableEq I] [DecidableEq R]
    {D : DecisionMatrix I R J} {o : J} {κ : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} :
    LinearProgramming.IsUnrestrictedIneqDualFeasible (tscLPMatrix D o) (tscLPCost D o κ)
      (Sum.elim π (Sum.elim Q P)) ↔ IsTScDualFeasible D o κ π Q P := by
  rw [LinearProgramming.isUnrestrictedIneqDualFeasible_iff, Sum.forall, Sum.forall, funext_iff,
    Sum.forall, Sum.forall]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, tscLPMatrix, Matrix.of_apply, tscLPCost, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, one_mul]
  have hInCol : ∀ i' : I, (∑ i, (if i = i' then D.input i o else 0) * Q i) =
      Q i' * D.input i' o := fun _ ↦ by simp [Finset.sum_ite_eq', mul_comm]
  have hOutCol : ∀ r' : R, (∑ r, (if r = r' then D.output r o else 0) * P r) =
      P r' * D.output r' o := fun _ ↦ by simp [Finset.sum_ite_eq', mul_comm]
  simp_rw [hInCol, hOutCol, isTScDualFeasible_iff, isPTDualFeasible_iff]
  refine ⟨fun ⟨⟨hi, hr, hw⟩, hπ, hQ, hP⟩ ↦ ⟨⟨hi, fun r ↦ ?_, hπ, hQ, hP⟩, hw ()⟩,
    fun ⟨⟨hi, hr, hπ, hQ, hP⟩, hw⟩ ↦ ⟨⟨hi, fun r ↦ ?_, fun _ ↦ hw⟩, hπ, hQ, hP⟩⟩
  · rw [← Finset.sum_neg_distrib]; simpa [neg_mul] using hr r
  · have hr' := hr r; rw [← Finset.sum_neg_distrib] at hr'; simpa [neg_mul] using hr'

private lemma tscLP_dualObj_eq {τ : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} :
    tscLPRHS (I := I) (R := R) (J := J) τ ⬝ᵥ Sum.elim π (Sum.elim Q P) = tapObj τ Q P := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, tscLPRHS,
    zero_mul, Finset.sum_const_zero, zero_add]
  rw [tapObj_def]; simp_rw [mul_comm τ]

/-- **Strong LP Duality for the TSc model**: whenever the TSc dual program is feasible, both TSc
primal and dual optimal solutions exist and attain zero duality gap. -/
theorem exists_tscPrimalOptimal_and_tscDualOptimal {D : DecisionMatrix I R J} {o : J}
    {κ τ : ℝ} (hDual : ∃ π Q P, IsTScDualFeasible D o κ π Q P) :
    ∃ v u w π Q P, IsTScPrimalOptimal D o κ τ v u w ∧ IsTScDualOptimal D o κ τ π Q P ∧
      tscObj D o κ v u w = tapObj τ Q P := by
  classical
  obtain ⟨v0, u0, w0, hP0⟩ := exists_tscPrimalFeasible (D := D) o τ
  obtain ⟨π0, Q0, P0, hD0⟩ := hDual
  obtain ⟨x, y, hxOpt, hyOpt, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible
      ⟨Sum.elim v0 (Sum.elim u0 (fun _ : Unit ↦ w0)), tscLP_primalFeasible_iff.mpr hP0⟩
      ⟨Sum.elim π0 (Sum.elim Q0 P0), tscLP_dualFeasible_iff.mpr hD0⟩
  let v : I → ℝ := fun i ↦ x (.inl i)
  let u : R → ℝ := fun r ↦ x (.inr (.inl r))
  let w : ℝ := x (.inr (.inr ()))
  let π : J → ℝ := fun j ↦ y (.inl j)
  let Q : I → ℝ := fun i ↦ y (.inr (.inl i))
  let P : R → ℝ := fun r ↦ y (.inr (.inr r))
  have hxEq : x = Sum.elim v (Sum.elim u (fun _ : Unit ↦ w)) := by ext (_ | _ | _) <;> rfl
  have hyEq : y = Sum.elim π (Sum.elim Q P) := by ext (_ | _ | _) <;> rfl
  rw [hxEq] at hxOpt hEq; rw [hyEq] at hyOpt hEq
  have hP := tscLP_primalFeasible_iff.mp hxOpt.isUnrestrictedIneqPrimalFeasible
  have hD := tscLP_dualFeasible_iff.mp hyOpt.isUnrestrictedIneqDualFeasible
  rw [tscLP_primalObj_eq, tscLP_dualObj_eq] at hEq
  exact ⟨v, u, w, π, Q, P, tsc_primalOptimal_of_eq hP hD hEq, tsc_dualOptimal_of_eq hP hD hEq, hEq⟩

/-- Any TSc primal optimal and dual optimal pair attains equal objective values. -/
theorem tsc_strong_duality_eq {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsTScPrimalOptimal D o κ τ v u w) (hD : IsTScDualOptimal D o κ τ π Q P) :
    tscObj D o κ v u w = tapObj τ Q P := by
  obtain ⟨_, _, _, _, _, _, hP', hD', hEq'⟩ :=
    exists_tscPrimalOptimal_and_tscDualOptimal (τ := τ) ⟨π, Q, P, hD.feasible⟩
  linarith [le_antisymm (hP.le_obj hP'.feasible) (hP'.le_obj hP.feasible),
    le_antisymm (hD'.le_tapObj hD.feasible) (hD.le_tapObj hD'.feasible)]
end

section
variable {I R J : Type*} [Fintype J] [Nonempty R]

/-- Under `[Nonempty R]`, every TSc dual-feasible solution `(π, Q, P)` has strictly positive SIC
scalar `0 < κ`. -/
theorem pos_of_isTScDualFeasible {D : DecisionMatrix I R J} {o : J} {κ : ℝ}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} (hD : IsTScDualFeasible D o κ π Q P) : 0 < κ := by
  obtain ⟨r₀⟩ := ‹Nonempty R›
  have hsum_pos : 0 < ∑ j, D.output r₀ j * π j := by
    linarith [hD.ptFeasible.output_eq r₀,
      mul_nonneg (hD.ptFeasible.p_nonneg r₀) (D.output_nonneg r₀ o), D.output_pos r₀ o]
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
  have hπ₀ : 0 < π j₀ := lt_of_le_of_ne (hD.ptFeasible.pi_nonneg j₀)
    (Ne.symm (right_ne_zero_of_mul hj₀))
  rw [← hD.sum_pi_eq]
  exact hπ₀.trans_le (Finset.single_le_sum (fun j _ ↦ hD.ptFeasible.pi_nonneg j)
    (Finset.mem_univ j₀))
end

section
variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J] [Nonempty I] [Nonempty R]

/-- Under `[Nonempty I] [Nonempty R]`, `0 < τ`, and `0 ≤ γ ≤ 1`, every TSc primal–dual feasible
pair has strictly positive affected virtual input `0 < avInput D v γ (κ * w) o`. -/
theorem avInput_pos_of_isTScFeasible {D : DecisionMatrix I R J} {o : J} {κ τ γ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hτ : 0 < τ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hP : IsTScPrimalFeasible D o τ v u w) (hD : IsTScDualFeasible D o κ π Q P) :
    0 < avInput D v γ (κ * w) o := by
  obtain ⟨hv, hu⟩ := tsc_price_pos hτ hP
  have hpvIn : 0 < pvInput D v o := by
    rw [pvInput_def]
    exact Finset.sum_pos (fun i _ ↦ mul_pos (hv i) (D.input_pos i o)) Finset.univ_nonempty
  have hpvOut : 0 < pvOutput D u o := by
    rw [pvOutput_def]
    exact Finset.sum_pos (fun r _ ↦ mul_pos (hu r) (D.output_pos r o)) Finset.univ_nonempty
  have hκ : 0 < κ := pos_of_isTScDualFeasible hD
  have hObjNN : 0 ≤ tscObj D o κ v u w :=
    (tapObj_nonneg hτ.le hD.ptFeasible.q_nonneg hD.ptFeasible.p_nonneg).trans
      (tsc_weak_duality hD hP)
  have hSub := avInput_sub_avOutput_eq_tscObj D o κ v u γ w
  rcases le_or_gt 0 w with hw | hw
  · have h1 : 0 ≤ (1 - γ) * (κ * w) :=
      mul_nonneg (sub_nonneg.mpr hγ1) (mul_nonneg hκ.le hw)
    rw [avInput_def]; linarith
  · have h2 : γ * (κ * w) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hγ0 (mul_nonpos_of_nonneg_of_nonpos hκ.le hw.le)
    have hOutPos : 0 < avOutput D u γ (κ * w) o := by rw [avOutput_def]; linarith
    linarith
end

end TScDuality

/-! ### 2. Step I → Step II Normalization, Efficiency Bounds, and Counterexample -/

section TScStepII

section
variable {I R J : Type*} [Fintype I]
/-- Step II goal-price normalization scalar `1 / avInput D v γ (κ * w) o`. -/
noncomputable def tscGoalScale (D : DecisionMatrix I R J) (o : J) (κ : ℝ)
    (v : I → ℝ) (γ w : ℝ) : ℝ := 1 / avInput D v γ (κ * w) o
theorem tscGoalScale_def (D : DecisionMatrix I R J) (o : J) (κ : ℝ) (v : I → ℝ) (γ w : ℝ) :
    tscGoalScale D o κ v γ w = 1 / avInput D v γ (κ * w) o := rfl
end

section
variable {I R J : Type*} [Fintype I] [Fintype R]

private lemma isTScPrimalFeasible_smul {D : DecisionMatrix I R J} {o : J} {τ t : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ} (ht : 0 ≤ t) (hP : IsTScPrimalFeasible D o τ v u w) :
    IsTScPrimalFeasible D o (t * τ) (t • v) (t • u) (t * w) :=
  isTScPrimalFeasible_iff.mpr
    ⟨fun j ↦ by rw [tscVirtualGap_smul]; exact mul_nonneg ht (hP.gap_nonneg j),
     fun i ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hP.input_ge i) ht,
     fun r ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hP.output_ge r) ht⟩

private lemma tsc_stepII_primalOptimal_of_pos_avInput {D : DecisionMatrix I R J} {o : J} {κ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w γ : ℝ} (hAv : 0 < avInput D v γ (κ * w) o)
    (hOpt : IsTScPrimalOptimal D o κ 1 v u w) :
    let t := tscGoalScale D o κ v γ w
    0 < t ∧ IsTScPrimalOptimal D o κ t (t • v) (t • u) (t * w) ∧
      avInput D (t • v) γ (κ * (t * w)) o = 1 := by
  intro t
  have ht : 0 < t := by
    rw [show t = tscGoalScale D o κ v γ w from rfl, tscGoalScale_def]; exact div_pos one_pos hAv
  have hFeas : IsTScPrimalFeasible D o t (t • v) (t • u) (t * w) := by
    simpa only [mul_one] using isTScPrimalFeasible_smul ht.le hOpt.feasible
  refine ⟨ht, isTScPrimalOptimal_iff.mpr ⟨hFeas, fun v' u' w' hP' ↦ ?_⟩, ?_⟩
  · have hP1 : IsTScPrimalFeasible D o 1 (t⁻¹ • v') (t⁻¹ • u') (t⁻¹ * w') := by
      simpa only [inv_mul_cancel₀ ht.ne'] using
        isTScPrimalFeasible_smul (inv_nonneg.mpr ht.le) hP'
    have hle := hOpt.le_obj hP1; rw [tscObj_smul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle ht.le
    rw [← tscObj_smul, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at hmul
    simpa only [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, ← mul_assoc, one_mul] using hmul
  · rw [show κ * (t * w) = t * (κ * w) by ring, avInput_smul,
      show t = tscGoalScale D o κ v γ w from rfl, tscGoalScale_def, one_div,
      inv_mul_cancel₀ hAv.ne']
end

section
variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]

/-- **Step I → Step II Dual Normalization**: a Step-I dual optimal `(π, Q, P)` at `τ = 1` remains
dual optimal at any nonnegative Step-II goal price `0 ≤ t`. -/
theorem tsc_stepII_dualOptimal {D : DecisionMatrix I R J} {o : J} {κ t : ℝ}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (ht : 0 ≤ t) (hOpt : IsTScDualOptimal D o κ 1 π Q P) :
    IsTScDualOptimal D o κ t π Q P :=
  isTScDualOptimal_iff.mpr ⟨hOpt.feasible, fun _ _ _ h' ↦ by
    have h1 := hOpt.le_tapObj h'; rw [tapObj_one, tapObj_one] at h1
    rw [tapObj_eq_mul_sum, tapObj_eq_mul_sum]; exact mul_le_mul_of_nonneg_left h1 ht⟩

variable [Nonempty I] [Nonempty R]

/-- **Step I → Step II Primal Normalization**: for any Step-I TSc primal optimal `(v, u, w)` and
dual-feasible `(π, Q, P)` with `0 ≤ γ ≤ 1`, scaling by `t = tscGoalScale D o κ v γ w > 0` produces
a Step-II primal optimal solution at `τ = t` with `avInput = 1`. -/
theorem tsc_stepII_primalOptimal {D : DecisionMatrix I R J} {o : J} {κ γ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hOpt : IsTScPrimalOptimal D o κ 1 v u w) (hD : IsTScDualFeasible D o κ π Q P) :
    let t := tscGoalScale D o κ v γ w
    0 < t ∧ IsTScPrimalOptimal D o κ t (t • v) (t • u) (t * w) ∧
      avInput D (t • v) γ (κ * (t * w)) o = 1 :=
  tsc_stepII_primalOptimal_of_pos_avInput
    (avInput_pos_of_isTScFeasible zero_lt_one hγ0 hγ1 hOpt.feasible hD) hOpt

/-- **TSc Efficiency Bounds**: for any TSc primal–dual feasible pair at `0 < τ` and `0 ≤ γ ≤ 1`
with `0 ≤ avOutput D u γ (κ * w) o`, `0 < avInput` holds automatically and both `tscEfficiency`
and `tscInefficiency` lie in `[0, 1]` and sum to `1`. -/
theorem tsc_efficiency_bounds {D : DecisionMatrix I R J} {o : J} {κ τ γ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hτ : 0 < τ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hP : IsTScPrimalFeasible D o τ v u w) (hD : IsTScDualFeasible D o κ π Q P)
    (hOut : 0 ≤ avOutput D u γ (κ * w) o) :
    0 < avInput D v γ (κ * w) o ∧
      0 ≤ tscEfficiency D v u γ (κ * w) o ∧ tscEfficiency D v u γ (κ * w) o ≤ 1 ∧
      0 ≤ tscInefficiency D v u γ (κ * w) o ∧ tscInefficiency D v u γ (κ * w) o ≤ 1 ∧
      tscEfficiency D v u γ (κ * w) o + tscInefficiency D v u γ (κ * w) o = 1 := by
  have hIn := avInput_pos_of_isTScFeasible hτ hγ0 hγ1 hP hD
  have hGap : 0 ≤ tscObj D o κ v u w :=
    (tapObj_nonneg hτ.le hD.ptFeasible.q_nonneg hD.ptFeasible.p_nonneg).trans
      (tsc_weak_duality hD hP)
  have hsub := avInput_sub_avOutput_eq_tscObj D o κ v u γ w
  have hSum := tscEfficiency_add_tscInefficiency (D := D) (v := v) (u := u) (γ := γ)
    (ω := κ * w) (o := o) hIn.ne'
  have hEff0 : 0 ≤ tscEfficiency D v u γ (κ * w) o := by
    rw [tscEfficiency_def]; exact div_nonneg hOut hIn.le
  have hIneff0 : 0 ≤ tscInefficiency D v u γ (κ * w) o := by
    rw [tscInefficiency_def, hsub]; exact div_nonneg hGap hIn.le
  exact ⟨hIn, hEff0, by linarith, hIneff0, by linarith, hSum⟩

/-- Strict TSc efficiency bounds in `(0, 1)` for a TSc primal–dual feasible pair at `0 < τ` and
`0 ≤ γ ≤ 1` when `0 < tscObj D o κ v u w` and `0 < avOutput D u γ (κ * w) o`. -/
theorem tsc_efficiency_strict_bounds {D : DecisionMatrix I R J} {o : J} {κ τ γ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hτ : 0 < τ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hP : IsTScPrimalFeasible D o τ v u w) (hD : IsTScDualFeasible D o κ π Q P)
    (hGap : 0 < tscObj D o κ v u w) (hOut : 0 < avOutput D u γ (κ * w) o) :
    0 < tscEfficiency D v u γ (κ * w) o ∧ tscEfficiency D v u γ (κ * w) o < 1 ∧
      0 < tscInefficiency D v u γ (κ * w) o ∧ tscInefficiency D v u γ (κ * w) o < 1 ∧
      tscEfficiency D v u γ (κ * w) o + tscInefficiency D v u γ (κ * w) o = 1 := by
  have hIn := avInput_pos_of_isTScFeasible hτ hγ0 hγ1 hP hD
  have hsub := avInput_sub_avOutput_eq_tscObj D o κ v u γ w
  have hSum := tscEfficiency_add_tscInefficiency (D := D) (v := v) (u := u) (γ := γ)
    (ω := κ * w) (o := o) hIn.ne'
  have hEff0 : 0 < tscEfficiency D v u γ (κ * w) o := by
    rw [tscEfficiency_def]; exact div_pos hOut hIn
  have hIneff0 : 0 < tscInefficiency D v u γ (κ * w) o := by
    rw [tscInefficiency_def, hsub]; exact div_pos hGap hIn
  exact ⟨hEff0, by linarith, hIneff0, by linarith, hSum⟩

/-- **Step-I / Step-II TSc Normalization and Efficiency Bounds**: for Step-I (`τ = 1`) optimal
TSc solutions `(v, u, w)` and `(π, Q, P)` with `γ = tapInputShare Q P` and sole sign condition
`0 ≤ avOutput D u γ (κ * w) o`, the Step-II scale `t = tscGoalScale D o κ v γ w` is strictly
positive, yields Step-II primal and dual optimal solutions with `avInput = 1`, preserves
`tscEfficiency` and `tscInefficiency`, and places both scores in `[0, 1]` with sum `1` (with
`0 < tscEfficiency` and `tscInefficiency < 1` whenever `0 < avOutput`). -/
theorem tsc_stepII_efficiency_bounds {D : DecisionMatrix I R J} {o : J} {κ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsTScPrimalOptimal D o κ 1 v u w) (hD : IsTScDualOptimal D o κ 1 π Q P)
    (hOut : 0 ≤ avOutput D u (tapInputShare Q P) (κ * w) o) :
    let γ := tapInputShare Q P
    let t := tscGoalScale D o κ v γ w
    0 < t ∧
      IsTScPrimalOptimal D o κ t (t • v) (t • u) (t * w) ∧
      IsTScDualOptimal D o κ t π Q P ∧
      avInput D (t • v) γ (κ * (t * w)) o = 1 ∧
      tscEfficiency D (t • v) (t • u) γ (κ * (t * w)) o =
        avOutput D (t • u) γ (κ * (t * w)) o ∧
      tscEfficiency D (t • v) (t • u) γ (κ * (t * w)) o =
        tscEfficiency D v u γ (κ * w) o ∧
      tscInefficiency D (t • v) (t • u) γ (κ * (t * w)) o =
        tscObj D o κ (t • v) (t • u) (t * w) ∧
      tscInefficiency D (t • v) (t • u) γ (κ * (t * w)) o =
        tscInefficiency D v u γ (κ * w) o ∧
      0 ≤ tscEfficiency D (t • v) (t • u) γ (κ * (t * w)) o ∧
      tscEfficiency D (t • v) (t • u) γ (κ * (t * w)) o ≤ 1 ∧
      0 ≤ tscInefficiency D (t • v) (t • u) γ (κ * (t * w)) o ∧
      tscInefficiency D (t • v) (t • u) γ (κ * (t * w)) o ≤ 1 ∧
      tscEfficiency D (t • v) (t • u) γ (κ * (t * w)) o +
        tscInefficiency D (t • v) (t • u) γ (κ * (t * w)) o = 1 ∧
      (0 < avOutput D u γ (κ * w) o →
        0 < tscEfficiency D (t • v) (t • u) γ (κ * (t * w)) o ∧
        tscInefficiency D (t • v) (t • u) γ (κ * (t * w)) o < 1) := by
  intro γ t
  have hγ0 : 0 ≤ γ := tapInputShare_nonneg hD.feasible.ptFeasible.q_nonneg
    hD.feasible.ptFeasible.p_nonneg
  have hγ1 : γ ≤ 1 := tapInputShare_le_one hD.feasible.ptFeasible.q_nonneg
    hD.feasible.ptFeasible.p_nonneg
  obtain ⟨ht, hP2, hIn2⟩ := tsc_stepII_primalOptimal hγ0 hγ1 hP hD.feasible
  have hD2 := tsc_stepII_dualOptimal ht.le hD
  have hmul : κ * (t * w) = t * (κ * w) := by ring
  have hEffEqOut : tscEfficiency D (t • v) (t • u) γ (κ * (t * w)) o =
      avOutput D (t • u) γ (κ * (t * w)) o := by rw [tscEfficiency_def, hIn2, div_one]
  have hEffInv : tscEfficiency D (t • v) (t • u) γ (κ * (t * w)) o =
      tscEfficiency D v u γ (κ * w) o := by
    rw [tscEfficiency_def, tscEfficiency_def, hmul, avOutput_smul, avInput_smul,
      mul_div_mul_left _ _ ht.ne']
  have hIneffEqObj : tscInefficiency D (t • v) (t • u) γ (κ * (t * w)) o =
      tscObj D o κ (t • v) (t • u) (t * w) := by
    rw [tscInefficiency_def, avInput_sub_avOutput_eq_tscObj, hIn2, div_one]
  have hIneffInv : tscInefficiency D (t • v) (t • u) γ (κ * (t * w)) o =
      tscInefficiency D v u γ (κ * w) o := by
    rw [tscInefficiency_def, tscInefficiency_def, avInput_sub_avOutput_eq_tscObj,
      avInput_sub_avOutput_eq_tscObj, tscObj_smul, hmul, avInput_smul,
      mul_div_mul_left _ _ ht.ne']
  obtain ⟨hIn1, hE0, hE1, hF0, hF1, hSum⟩ :=
    tsc_efficiency_bounds zero_lt_one hγ0 hγ1 hP.feasible hD.feasible hOut
  rw [← hEffInv] at hE0 hE1 hSum
  rw [← hIneffInv] at hF0 hF1 hSum
  refine ⟨ht, hP2, hD2, hIn2, hEffEqOut, hEffInv, hIneffEqObj, hIneffInv, hE0, hE1, hF0, hF1,
    hSum, fun hOutPos ↦ ?_⟩
  have hEPos : 0 < tscEfficiency D (t • v) (t • u) γ (κ * (t * w)) o := by
    rw [hEffInv, tscEfficiency_def]; exact div_pos hOutPos hIn1
  exact ⟨hEPos, by linarith⟩
end

end TScStepII

section TScThm3Erratum

private noncomputable def ce3Input : Matrix (Fin 2) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 50 | 0, 1 => 5 | 0, 2 => 1 | 0, 3 => 100 | 0, 4 => 50 | 0, 5 => 50
    | 1, 0 => 100 | 1, 1 => 1 | 1, 2 => 10 | 1, 3 => 5 | 1, 4 => 10 | 1, 5 => 100

private noncomputable def ce3Output : Matrix (Fin 1) (Fin 6) ℝ :=
  Matrix.of fun _ j ↦ match j with | 0 => 1 | 1 => 5 | 2 => 50 | 3 => 1 | 4 => 10 | 5 => 1

private noncomputable def ce3Matrix : DecisionMatrix (Fin 2) (Fin 1) (Fin 6) where
  input := ce3Input
  output := ce3Output
  input_pos i j := by fin_cases i <;> fin_cases j <;> simp [ce3Input]
  output_pos r j := by fin_cases r; fin_cases j <;> simp [ce3Output]

/-- Counterexample showing that on a strictly positive `DecisionMatrix (Fin 2) (Fin 1) (Fin 6)`
with `n = 6 ≥ 2(m+s)` and `κ = 1/2` (inside `(1/50, 10)`), the optimal Step-I and Step-II
solutions have `0 < avInput` and `0 < tscObj`, yet `avOutput < 0`, `tscEfficiency < 0`, and
`1 < tscInefficiency`. -/
theorem exists_tsc_neg_efficiency_counterexample :
    ∃ (D : DecisionMatrix (Fin 2) (Fin 1) (Fin 6)) (o : Fin 6) (κ : ℝ)
      (v : Fin 2 → ℝ) (u : Fin 1 → ℝ) (w : ℝ) (π : Fin 6 → ℝ) (Q : Fin 2 → ℝ) (P : Fin 1 → ℝ),
      IsTScPrimalOptimal D o κ 1 v u w ∧ IsTScDualOptimal D o κ 1 π Q P ∧
      let γ := tapInputShare Q P
      let t := tscGoalScale D o κ v γ w
      0 < t ∧ IsTScPrimalOptimal D o κ t (t • v) (t • u) (t * w) ∧
      IsTScDualOptimal D o κ t π Q P ∧ avOutput D (t • u) γ (κ * (t * w)) o < 0 ∧
      tscEfficiency D (t • v) (t • u) γ (κ * (t * w)) o < 0 ∧
      1 < tscInefficiency D (t • v) (t • u) γ (κ * (t * w)) o := by
  let κ : ℝ := 1 / 2
  let v : Fin 2 → ℝ := ![1 / 50, 1 / 100]
  let u : Fin 1 → ℝ := ![1]
  let w : ℝ := 1247 / 25
  let π : Fin 6 → ℝ := ![0, 0, 1 / 2, 0, 0, 0]
  let Q : Fin 2 → ℝ := ![99 / 100, 19 / 20]
  let P : Fin 1 → ℝ := ![24]
  have hP : IsTScPrimalFeasible ce3Matrix 0 1 v u w := isTScPrimalFeasible_iff.mpr
    ⟨fun j ↦ by fin_cases j <;> simp [tscVirtualGap_def, pvInput_def, pvOutput_def,
      Fin.sum_univ_succ, ce3Matrix, ce3Input, ce3Output, v, u, w] <;> norm_num,
     fun i ↦ by fin_cases i <;> simp [ce3Matrix, ce3Input, v],
     fun r ↦ by fin_cases r; simp [ce3Matrix, ce3Output, u]⟩
  have hD : IsTScDualFeasible ce3Matrix 0 κ π Q P := isTScDualFeasible_iff.mpr
    ⟨isPTDualFeasible_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_succ, ce3Matrix, ce3Input, π, Q] <;> norm_num,
       fun r ↦ by fin_cases r; simp [Fin.sum_univ_succ, ce3Matrix, ce3Output, π, P]; norm_num,
       fun j ↦ by fin_cases j <;> simp [π],
       fun i ↦ by fin_cases i <;> simp [Q] <;> norm_num,
       fun r ↦ by fin_cases r; simp [P]⟩,
     by simp [Fin.sum_univ_succ, π, κ]⟩
  have heq : tscObj ce3Matrix 0 κ v u w = tapObj 1 Q P := by
    simp [tscObj_def, tapObj_def, pvInput_def, pvOutput_def, Fin.sum_univ_succ,
      ce3Matrix, ce3Input, ce3Output, v, u, w, κ, Q, P]; norm_num
  have hPopt := tsc_primalOptimal_of_eq hP hD heq
  have hDopt := tsc_dualOptimal_of_eq hP hD heq
  let γ : ℝ := tapInputShare Q P
  have hγ : γ = 97 / 1297 := by simp [γ, tapInputShare_def, Fin.sum_univ_succ, Q, P]; norm_num
  have hAvOut : avOutput ce3Matrix u γ (κ * w) 0 < 0 := by
    rw [avOutput_def, hγ, pvOutput_def]; simp [ce3Matrix, ce3Output, u, κ, w]; norm_num
  obtain ⟨ht, hP2, hIn2⟩ := tsc_stepII_primalOptimal
    (tapInputShare_nonneg hD.ptFeasible.q_nonneg hD.ptFeasible.p_nonneg)
    (tapInputShare_le_one hD.ptFeasible.q_nonneg hD.ptFeasible.p_nonneg) hPopt hD
  let t : ℝ := tscGoalScale ce3Matrix 0 κ v γ w
  have hOut2 : avOutput ce3Matrix (t • u) γ (κ * (t * w)) 0 < 0 := by
    rw [show κ * (t * w) = t * (κ * w) by ring, avOutput_smul]
    exact mul_neg_of_pos_of_neg ht hAvOut
  have hEff2 : tscEfficiency ce3Matrix (t • v) (t • u) γ (κ * (t * w)) 0 < 0 := by
    rw [tscEfficiency_def, hIn2, div_one]; exact hOut2
  have hIneff2 : 1 < tscInefficiency ce3Matrix (t • v) (t • u) γ (κ * (t * w)) 0 := by
    linarith [tscEfficiency_add_tscInefficiency (D := ce3Matrix) (v := t • v) (u := t • u)
      (γ := γ) (ω := κ * (t * w)) (o := 0) (by linarith [hIn2])]
  exact ⟨ce3Matrix, 0, κ, v, u, w, π, Q, P, hPopt, hDopt, ht, hP2,
    tsc_stepII_dualOptimal ht.le hDopt, hOut2, hEff2, hIneff2⟩

end TScThm3Erratum

/-! ### 3. TSc Benchmarks, Adjusted Efficiency, and Counterexample -/

section TScBenchmarks

section
variable {I R J : Type*}
/-- TSc benchmark input `D.input i o * (1 - Q i)`. -/
def tscBenchmarkInput (D : DecisionMatrix I R J) (o : J) (Q : I → ℝ) (i : I) : ℝ :=
  D.input i o * (1 - Q i)
/-- TSc benchmark output `D.output r o * (1 + P r)`. -/
def tscBenchmarkOutput (D : DecisionMatrix I R J) (o : J) (P : R → ℝ) (r : R) : ℝ :=
  D.output r o * (1 + P r)
theorem tscBenchmarkInput_def {D : DecisionMatrix I R J} {o : J} {Q : I → ℝ} {i : I} :
    tscBenchmarkInput D o Q i = D.input i o * (1 - Q i) := rfl
theorem tscBenchmarkOutput_def {D : DecisionMatrix I R J} {o : J} {P : R → ℝ} {r : R} :
    tscBenchmarkOutput D o P r = D.output r o * (1 + P r) := rfl
end

section
variable {I R J : Type*} [Fintype J]
/-- In a dual-feasible TSc solution `(π, Q, P)`, `tscBenchmarkInput` equals the peer-weighted
input combination `∑ j, D.input i j * π j`. -/
theorem tscBenchmarkInput_eq_sum {D : DecisionMatrix I R J} {o : J} {κ : ℝ}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} (hD : IsTScDualFeasible D o κ π Q P) (i : I) :
    tscBenchmarkInput D o Q i = ∑ j, D.input i j * π j := by
  rw [tscBenchmarkInput_def]; linarith [hD.ptFeasible.input_eq i]
/-- In a dual-feasible TSc solution `(π, Q, P)`, `tscBenchmarkOutput` equals the peer-weighted
output combination `∑ j, D.output r j * π j`. -/
theorem tscBenchmarkOutput_eq_sum {D : DecisionMatrix I R J} {o : J} {κ : ℝ}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} (hD : IsTScDualFeasible D o κ π Q P) (r : R) :
    tscBenchmarkOutput D o P r = ∑ j, D.output r j * π j := by
  rw [tscBenchmarkOutput_def]; linarith [hD.ptFeasible.output_eq r]
/-- Coordinatewise nonnegativity of TSc benchmarks for any dual-feasible `(π, Q, P)`. -/
theorem tscBenchmark_nonneg {D : DecisionMatrix I R J} {o : J} {κ : ℝ}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} (hD : IsTScDualFeasible D o κ π Q P) :
    (∀ i, 0 ≤ tscBenchmarkInput D o Q i) ∧ (∀ r, 0 ≤ tscBenchmarkOutput D o P r) :=
  ⟨fun i ↦ by rw [tscBenchmarkInput_eq_sum hD]; exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (D.input_nonneg i j) (hD.ptFeasible.pi_nonneg j),
   fun r ↦ by rw [tscBenchmarkOutput_eq_sum hD]; exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (D.output_nonneg r j) (hD.ptFeasible.pi_nonneg j)⟩
/-- Strict positivity of TSc benchmarks when `0 < κ`. -/
theorem tscBenchmark_pos {D : DecisionMatrix I R J} {o : J} {κ : ℝ}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} (hκ : 0 < κ) (hD : IsTScDualFeasible D o κ π Q P) :
    (∀ i, 0 < tscBenchmarkInput D o Q i) ∧ (∀ r, 0 < tscBenchmarkOutput D o P r) := by
  have ⟨j0, hj0⟩ : ∃ j0, 0 < π j0 := by
    by_contra hle; push Not at hle
    linarith [Finset.sum_nonpos (s := Finset.univ) fun j _ ↦ hle j, hD.sum_pi_eq]
  refine ⟨fun i ↦ ?_, fun r ↦ ?_⟩
  · rw [tscBenchmarkInput_eq_sum hD]
    exact lt_of_lt_of_le (mul_pos (D.input_pos i j0) hj0)
      (Finset.single_le_sum (f := fun j ↦ D.input i j * π j)
        (fun j _ ↦ mul_nonneg (D.input_nonneg i j) (hD.ptFeasible.pi_nonneg j))
        (Finset.mem_univ j0))
  · rw [tscBenchmarkOutput_eq_sum hD]
    exact lt_of_lt_of_le (mul_pos (D.output_pos r j0) hj0)
      (Finset.single_le_sum (f := fun j ↦ D.output r j * π j)
        (fun j _ ↦ mul_nonneg (D.output_nonneg r j) (hD.ptFeasible.pi_nonneg j))
        (Finset.mem_univ j0))

end

section
variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]

/-- Evaluating the benchmark `(x̂, ŷ)` with optimal multipliers `(v, u, w)` against the original
peers `J` at SIC scalar `κ` achieves zero virtual gap `v · x̂ - u · ŷ + κ w = 0`. -/
theorem tsc_adjusted_target_zero_gap {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsTScPrimalOptimal D o κ τ v u w) (hD : IsTScDualOptimal D o κ τ π Q P) :
    let xHat := tscBenchmarkInput D o Q
    let yHat := tscBenchmarkOutput D o P
    (∑ i, v i * xHat i) - (∑ r, u r * yHat r) + κ * w = 0 := by
  intro xHat yHat
  have hcs := (tsc_complementary_slackness_iff hD.feasible hP.feasible).mp
    (tsc_strong_duality_eq hP hD)
  have h1 : ∑ i, v i * xHat i = ∑ i, (∑ j, v i * D.input i j * π j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show xHat i = tscBenchmarkInput D o Q i from rfl, tscBenchmarkInput_eq_sum hD.feasible,
      Finset.mul_sum]
    simp_rw [mul_assoc]
  have h2 : ∑ r, u r * yHat r = ∑ r, (∑ j, u r * D.output r j * π j) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show yHat r = tscBenchmarkOutput D o P r from rfl, tscBenchmarkOutput_eq_sum hD.feasible,
      Finset.mul_sum]
    simp_rw [mul_assoc]
  have h3 : (∑ j, tscVirtualGap D v u w j * π j) =
      (∑ i, v i * xHat i) - (∑ r, u r * yHat r) + κ * w := by
    rw [h1, h2, Finset.sum_comm, Finset.sum_comm (f := fun r j ↦ u r * D.output r j * π j)]
    have hκ : κ * w = ∑ j, w * π j := by
      rw [← hD.feasible.sum_pi_eq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hκ]
    simp_rw [tscVirtualGap_def, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      pvInput_def, pvOutput_def, Finset.sum_mul]
  have hz : ∑ j, tscVirtualGap D v u w j * π j = 0 := Finset.sum_eq_zero fun j _ ↦ hcs.1 j
  linarith

/-- When `0 < τ` and `0 ≤ (1 - κ) * w` (for example `κ = 1`, `w = 0`, or `κ ≤ 1 ∧ 0 ≤ w`),
replacing DMU-`o` in-place via `D.replaceDMU` yields optimal adjusted TSc TAP and TVG equal to `0`,
strictly positive `avInput`, adjusted `tscEfficiency = 1`, and adjusted `tscInefficiency = 0` for
every partition share `γ ∈ Set.Icc 0 1` (including `tapInputShare 0 0`). -/
theorem tsc_adjusted_efficiency_eq_one [Nonempty I] [Nonempty R] [DecidableEq J]
    {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hτ : 0 < τ) (hP : IsTScPrimalOptimal D o κ τ v u w)
    (hD : IsTScDualOptimal D o κ τ π Q P) (hw : 0 ≤ (1 - κ) * w) :
    let hxPos : ∀ i, 0 < tscBenchmarkInput D o Q i :=
      (tscBenchmark_pos (pos_of_isTScDualFeasible hD.feasible) hD.feasible).1
    let hyPos : ∀ r, 0 < tscBenchmarkOutput D o P r :=
      (tscBenchmark_pos (pos_of_isTScDualFeasible hD.feasible) hD.feasible).2
    let Dadj := D.replaceDMU o (tscBenchmarkInput D o Q) (tscBenchmarkOutput D o P) hxPos hyPos
    let γ₀ := tapInputShare (0 : I → ℝ) (0 : R → ℝ)
    IsTScDualOptimal Dadj o κ τ π 0 0 ∧
      tapObj τ (0 : I → ℝ) (0 : R → ℝ) = 0 ∧
      (∃ v' u' w', IsTScPrimalOptimal Dadj o κ τ v' u' w' ∧
        tscObj Dadj o κ v' u' w' = 0 ∧
        tscEfficiency Dadj v' u' γ₀ (κ * w') o = 1 ∧
        ∀ γ ∈ Set.Icc (0 : ℝ) 1,
          0 < avInput Dadj v' γ (κ * w') o ∧
          tscEfficiency Dadj v' u' γ (κ * w') o = 1 ∧
          tscInefficiency Dadj v' u' γ (κ * w') o = 0) ∧
      (∀ v' u' w', IsTScPrimalOptimal Dadj o κ τ v' u' w' →
        tscObj Dadj o κ v' u' w' = 0 ∧
        tscEfficiency Dadj v' u' γ₀ (κ * w') o = 1 ∧
        ∀ γ ∈ Set.Icc (0 : ℝ) 1,
          0 < avInput Dadj v' γ (κ * w') o ∧
          tscEfficiency Dadj v' u' γ (κ * w') o = 1 ∧
          tscInefficiency Dadj v' u' γ (κ * w') o = 0) := by
  intro hxPos hyPos Dadj γ₀
  have hDadj : IsTScDualFeasible Dadj o κ π 0 0 := by
    rcases eq_or_lt_of_le (tapObj_nonneg hτ.le hD.feasible.ptFeasible.q_nonneg
        hD.feasible.ptFeasible.p_nonneg) with hTapEq0 | hTapPos
    · have hSum0 : (∑ i, Q i) + ∑ r, P r = 0 :=
        (mul_eq_zero.mp (by rw [← tapObj_eq_mul_sum, ← hTapEq0])).resolve_left hτ.ne'
      have hQsumNN :=
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hD.feasible.ptFeasible.q_nonneg i
      have hPsumNN :=
        Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ hD.feasible.ptFeasible.p_nonneg r
      have hQ0 : Q = 0 := funext fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg
        fun i' _ ↦ hD.feasible.ptFeasible.q_nonneg i').mp (by linarith) i (Finset.mem_univ i)
      have hP0 : P = 0 := funext fun r ↦ (Finset.sum_eq_zero_iff_of_nonneg
        fun r' _ ↦ hD.feasible.ptFeasible.p_nonneg r').mp (by linarith) r (Finset.mem_univ r)
      have hDadjEq : Dadj = D := by
        ext i j
        · by_cases hj : j = o
          · subst hj; simp [Dadj, tscBenchmarkInput_def, hQ0]
          · exact DecisionMatrix.replaceDMU_input_ne _ _ _ _ _ _ _ hj
        · by_cases hj : j = o
          · subst hj; simp [Dadj, tscBenchmarkOutput_def, hP0]
          · exact DecisionMatrix.replaceDMU_output_ne _ _ _ _ _ _ _ hj
      simpa only [hDadjEq, hQ0, hP0] using hD.feasible
    · have hObjPos : 0 < tscObj D o κ v u w := (tsc_strong_duality_eq hP hD).symm ▸ hTapPos
      have hGapPos : 0 < tscVirtualGap D v u w o := by
        rw [tscVirtualGap_def]
        rw [tscObj_def] at hObjPos
        linarith
      have hcs_o := ((tsc_complementary_slackness_iff hD.feasible hP.feasible).mp
        (tsc_strong_duality_eq hP hD)).1 o
      have hπo : π o = 0 := (mul_eq_zero.mp hcs_o).resolve_left hGapPos.ne'
      exact isTScDualFeasible_iff.mpr
        ⟨isPTDualFeasible_iff.mpr ⟨fun i ↦ by
          simp only [Dadj, DecisionMatrix.replaceDMU_input_self]
          rw [tscBenchmarkInput_eq_sum hD.feasible, ← Finset.add_sum_erase _ _ (Finset.mem_univ o),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ o), hπo, mul_zero, mul_zero, zero_add,
            zero_add, Pi.zero_apply, zero_mul, add_zero]
          exact Finset.sum_congr rfl fun j hj ↦ by
            rw [DecisionMatrix.replaceDMU_input_ne _ _ _ _ _ _ _ (Finset.ne_of_mem_erase hj)],
         fun r ↦ by
          simp only [Dadj, DecisionMatrix.replaceDMU_output_self]
          rw [tscBenchmarkOutput_eq_sum hD.feasible, ← Finset.add_sum_erase _ _ (Finset.mem_univ o),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ o), hπo, mul_zero, mul_zero, zero_add,
            zero_add, Pi.zero_apply, zero_mul, add_zero]
          congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
            rw [DecisionMatrix.replaceDMU_output_ne _ _ _ _ _ _ _ (Finset.ne_of_mem_erase hj)],
         hD.feasible.ptFeasible.pi_nonneg, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩, hD.feasible.sum_pi_eq⟩
  have hTap0 : tapObj τ (0 : I → ℝ) (0 : R → ℝ) = 0 := by simp [tapObj_def]
  have h0le : ∀ π' Q' P', IsTScDualFeasible Dadj o κ π' Q' P' → tapObj τ Q' P' ≤ 0 := by
    intro π' Q' P' hD'
    have hpvInAdj : pvInput Dadj v o = ∑ i, v i * tscBenchmarkInput D o Q i := by
      rw [pvInput_def]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [DecisionMatrix.replaceDMU_input_self]
    have hpvOutAdj : pvOutput Dadj u o = ∑ r, u r * tscBenchmarkOutput D o P r := by
      rw [pvOutput_def]; exact Finset.sum_congr rfl fun r _ ↦ by
        rw [DecisionMatrix.replaceDMU_output_self]
    have hObj0 : tscObj Dadj o κ v u w = 0 := by
      rw [tscObj_def, hpvInAdj, hpvOutAdj]; exact tsc_adjusted_target_zero_gap hP hD
    have hGapAdj_nonneg : ∀ j, 0 ≤ tscVirtualGap Dadj v u w j := fun j ↦ by
      by_cases hj : j = o
      · subst hj; rw [tscVirtualGap_def, hpvInAdj, hpvOutAdj]
        linarith [tsc_adjusted_target_zero_gap hP hD]
      · have hin : ∀ i, v i * Dadj.input i j = v i * D.input i j := fun i ↦ by
          rw [DecisionMatrix.replaceDMU_input_ne _ _ _ _ _ _ _ hj]
        have hout : ∀ r, u r * Dadj.output r j = u r * D.output r j := fun r ↦ by
          rw [DecisionMatrix.replaceDMU_output_ne _ _ _ _ _ _ _ hj]
        rw [tscVirtualGap_def, pvInput_def, pvOutput_def]; simp_rw [hin, hout]
        have hgj := hP.feasible.gap_nonneg j
        rwa [tscVirtualGap_def, pvInput_def, pvOutput_def] at hgj
    have hGapId := tsc_duality_gap_eq (D := Dadj) (o := o) (κ := κ) (τ := 0)
      (v := v) (u := u) (w := w) hD'
    simp only [tapObj_zero, sub_zero, hObj0] at hGapId
    obtain ⟨hvPos, huPos⟩ := tsc_price_pos hτ hP.feasible
    have h1 : ∀ j ∈ (Finset.univ : Finset J), 0 ≤ tscVirtualGap Dadj v u w j * π' j :=
      fun j _ ↦ mul_nonneg (hGapAdj_nonneg j) (hD'.ptFeasible.pi_nonneg j)
    have h2 : ∀ i ∈ (Finset.univ : Finset I), 0 ≤ Dadj.input i o * v i * Q' i :=
      fun i _ ↦ mul_nonneg (mul_nonneg (Dadj.input_nonneg i o) (hvPos i).le)
        (hD'.ptFeasible.q_nonneg i)
    have h3 : ∀ r ∈ (Finset.univ : Finset R), 0 ≤ Dadj.output r o * u r * P' r :=
      fun r _ ↦ mul_nonneg (mul_nonneg (Dadj.output_nonneg r o) (huPos r).le)
        (hD'.ptFeasible.p_nonneg r)
    have hs1 := Finset.sum_nonneg h1
    have hs2 := Finset.sum_nonneg h2
    have hs3 := Finset.sum_nonneg h3
    have hz2 := (Finset.sum_eq_zero_iff_of_nonneg h2).mp (by linarith)
    have hz3 := (Finset.sum_eq_zero_iff_of_nonneg h3).mp (by linarith)
    have hQ0 : ∀ i, Q' i = 0 := fun i ↦ (mul_eq_zero.mp (hz2 i (Finset.mem_univ i))).resolve_left
      (mul_pos (Dadj.input_pos i o) (hvPos i)).ne'
    have hP0 : ∀ r, P' r = 0 := fun r ↦ (mul_eq_zero.mp (hz3 r (Finset.mem_univ r))).resolve_left
      (mul_pos (Dadj.output_pos r o) (huPos r)).ne'
    simp [tapObj_def, hQ0, hP0]
  have hDadjOpt : IsTScDualOptimal Dadj o κ τ π 0 0 :=
    isTScDualOptimal_iff.mpr ⟨hDadj, fun π' Q' P' h' ↦ (h0le π' Q' P' h').trans_eq hTap0.symm⟩
  have hγ₀_mem : γ₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨tapInputShare_nonneg (fun _ ↦ le_rfl) (fun _ ↦ le_rfl),
      tapInputShare_le_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)⟩
  have hForall : ∀ v' u' w', IsTScPrimalOptimal Dadj o κ τ v' u' w' →
      tscObj Dadj o κ v' u' w' = 0 ∧
      tscEfficiency Dadj v' u' γ₀ (κ * w') o = 1 ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) 1,
        0 < avInput Dadj v' γ (κ * w') o ∧
        tscEfficiency Dadj v' u' γ (κ * w') o = 1 ∧
        tscInefficiency Dadj v' u' γ (κ * w') o = 0 :=
    fun v' u' w' hP' ↦ by
      have hObj : tscObj Dadj o κ v' u' w' = 0 := by rw [tsc_strong_duality_eq hP' hDadjOpt, hTap0]
      have hUnit : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
          0 < avInput Dadj v' γ (κ * w') o ∧
          tscEfficiency Dadj v' u' γ (κ * w') o = 1 ∧
          tscInefficiency Dadj v' u' γ (κ * w') o = 0 := fun γ hγ ↦ by
        have hInPos := avInput_pos_of_isTScFeasible hτ hγ.1 hγ.2 hP'.feasible hDadj
        refine ⟨hInPos, ?_, ?_⟩
        · rw [tscEfficiency_def, show avOutput Dadj u' γ (κ * w') o = avInput Dadj v' γ (κ * w') o
            by linarith [avInput_sub_avOutput_eq_tscObj Dadj o κ v' u' γ w'], div_self hInPos.ne']
        · rw [tscInefficiency_def, avInput_sub_avOutput_eq_tscObj, hObj, zero_div]
      exact ⟨hObj, (hUnit γ₀ hγ₀_mem).2.1, hUnit⟩
  obtain ⟨v', u', w', _, _, _, hP', _, _⟩ :=
    exists_tscPrimalOptimal_and_tscDualOptimal (D := Dadj) (o := o) (κ := κ) (τ := τ)
      ⟨π, 0, 0, hDadj⟩
  exact ⟨hDadjOpt, hTap0, ⟨v', u', w', hP', hForall v' u' w' hP'⟩, hForall⟩
end

end TScBenchmarks

section TScThm4Erratum

private noncomputable def ce4Input : Matrix (Fin 2) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 11 | 0, 1 => 9 | 0, 2 => 1 | 0, 3 => 5 | 0, 4 => 7 | 0, 5 => 8 | 0, 6 => 9
    | 0, 7 => 10 | 1, 0 => 9 | 1, 1 => 7 | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 2 | 1, 5 => 3
    | 1, 6 => 4 | 1, 7 => 5

private noncomputable def ce4Output : Matrix (Fin 2) (Fin 8) ℝ :=
  Matrix.of fun r j ↦ match r, j with
    | 0, 0 => 15 | 0, 1 => 10 | 0, 2 => 8 | 0, 3 => 17 | 0, 4 => 4 | 0, 5 => 5 | 0, 6 => 3
    | 0, 7 => 4 | 1, 0 => 3 | 1, 1 => 20 | 1, 2 => 5 | 1, 3 => 7 | 1, 4 => 6 | 1, 5 => 5
    | 1, 6 => 7 | 1, 7 => 5

private noncomputable def ce4Matrix : DecisionMatrix (Fin 2) (Fin 2) (Fin 8) where
  input := ce4Input
  output := ce4Output
  input_pos i j := by fin_cases i <;> fin_cases j <;> simp [ce4Input]
  output_pos r j := by fin_cases r <;> fin_cases j <;> simp [ce4Output]

/-- Counterexample showing that on a strictly positive `DecisionMatrix (Fin 2) (Fin 2) (Fin 8)`
with `n = 8 ≥ 2(m+s)`, `κ = 3`, and `π 0 = 0`, replacing DMU-`0` in-place via `D.replaceDMU` by
its benchmark `(x̂, ŷ)` leaves a strictly positive adjusted optimal TAP and TVG gap
(`1402 / 2145 > 0`) and adjusted TSc efficiency `< 1`. -/
theorem exists_tsc_adjusted_pos_gap_counterexample :
    ∃ (D : DecisionMatrix (Fin 2) (Fin 2) (Fin 8)) (o : Fin 8) (κ : ℝ)
      (v : Fin 2 → ℝ) (u : Fin 2 → ℝ) (w : ℝ) (π : Fin 8 → ℝ) (Q : Fin 2 → ℝ) (P : Fin 2 → ℝ)
      (hxPos : ∀ i, 0 < tscBenchmarkInput D o Q i)
      (hyPos : ∀ r, 0 < tscBenchmarkOutput D o P r),
      IsTScPrimalOptimal D o κ 1 v u w ∧ IsTScDualOptimal D o κ 1 π Q P ∧ π o = 0 ∧
      let Dadj := D.replaceDMU o (tscBenchmarkInput D o Q) (tscBenchmarkOutput D o P) hxPos hyPos
      ∃ v' u' w' π' Q' P',
        IsTScPrimalOptimal Dadj o κ 1 v' u' w' ∧ IsTScDualOptimal Dadj o κ 1 π' Q' P' ∧
        0 < tapObj 1 Q' P' ∧ 0 < tscObj Dadj o κ v' u' w' ∧
        let γ' := tapInputShare Q' P'
        0 < avInput Dadj v' γ' (κ * w') o ∧ tscEfficiency Dadj v' u' γ' (κ * w') o < 1 := by
  let κ : ℝ := 3
  let v : Fin 2 → ℝ := ![67 / 120, 1 / 9]
  let u : Fin 2 → ℝ := ![1 / 15, 1 / 3]
  let w : ℝ := 551 / 360
  let π : Fin 8 → ℝ := ![0, 1, 2, 0, 0, 0, 0, 0]
  let Q : Fin 2 → ℝ := ![0, 0]
  let P : Fin 2 → ℝ := ![11 / 15, 9]
  have hP : IsTScPrimalFeasible ce4Matrix 0 1 v u w := isTScPrimalFeasible_iff.mpr
    ⟨fun j ↦ by fin_cases j <;> simp [tscVirtualGap_def, pvInput_def, pvOutput_def,
      Fin.sum_univ_succ, ce4Matrix, ce4Input, ce4Output, v, u, w] <;> norm_num,
     fun i ↦ by fin_cases i <;> simp [ce4Matrix, ce4Input, v]; norm_num,
     fun r ↦ by fin_cases r <;> simp [ce4Matrix, ce4Output, u]⟩
  have hD : IsTScDualFeasible ce4Matrix 0 κ π Q P := isTScDualFeasible_iff.mpr
    ⟨isPTDualFeasible_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_succ, ce4Matrix, ce4Input, π, Q] <;> norm_num,
       fun r ↦ by fin_cases r <;> simp [Fin.sum_univ_succ, ce4Matrix, ce4Output, π, P] <;> norm_num,
       fun j ↦ by fin_cases j <;> simp [π],
       fun i ↦ by fin_cases i <;> simp [Q],
       fun r ↦ by fin_cases r <;> simp [P]; norm_num⟩,
     by simp [Fin.sum_univ_succ, π, κ]; norm_num⟩
  have heq : tscObj ce4Matrix 0 κ v u w = tapObj 1 Q P := by
    simp [tscObj_def, tapObj_def, pvInput_def, pvOutput_def, Fin.sum_univ_succ,
      ce4Matrix, ce4Input, ce4Output, v, u, w, κ, Q, P]; norm_num
  have hPopt := tsc_primalOptimal_of_eq hP hD heq
  have hDopt := tsc_dualOptimal_of_eq hP hD heq
  have hxPos := (tscBenchmark_pos (by norm_num : (0 : ℝ) < κ) hD).1
  have hyPos := (tscBenchmark_pos (by norm_num : (0 : ℝ) < κ) hD).2
  let Dadj := ce4Matrix.replaceDMU 0 (tscBenchmarkInput ce4Matrix 0 Q)
    (tscBenchmarkOutput ce4Matrix 0 P) hxPos hyPos
  have hInAdj0 : Dadj.input 0 0 = 11 := by
    simp [Dadj, tscBenchmarkInput_def, ce4Matrix, ce4Input, Q]
  have hInAdj1 : Dadj.input 1 0 = 9 := by
    simp [Dadj, tscBenchmarkInput_def, ce4Matrix, ce4Input, Q]
  have hOutAdj0 : Dadj.output 0 0 = 26 := by
    simp [Dadj, tscBenchmarkOutput_def, ce4Matrix, ce4Output, P]; norm_num
  have hOutAdj1 : Dadj.output 1 0 = 30 := by
    simp [Dadj, tscBenchmarkOutput_def, ce4Matrix, ce4Output, P]; norm_num
  have hInAdj_ne : ∀ (i : Fin 2) (j : Fin 8), j ≠ 0 → Dadj.input i j = ce4Input i j :=
    fun _ _ hj ↦ DecisionMatrix.replaceDMU_input_ne _ _ _ _ _ _ _ hj
  have hOutAdj_ne : ∀ (r : Fin 2) (j : Fin 8), j ≠ 0 → Dadj.output r j = ce4Output r j :=
    fun _ _ hj ↦ DecisionMatrix.replaceDMU_output_ne _ _ _ _ _ _ _ hj
  let v' : Fin 2 → ℝ := ![1 / 11, 1 / 9]
  let u' : Fin 2 → ℝ := ![1 / 26, 1423 / 32175]
  let w' : ℝ := 701 / 2145
  let π' : Fin 8 → ℝ := ![3 / 5, 0, 12 / 5, 0, 0, 0, 0, 0]
  let Q' : Fin 2 → ℝ := ![2 / 11, 2 / 15]
  let P' : Fin 2 → ℝ := ![22 / 65, 0]
  have hP' : IsTScPrimalFeasible Dadj 0 1 v' u' w' := isTScPrimalFeasible_iff.mpr
    ⟨fun j ↦ by fin_cases j <;> simp [tscVirtualGap_def, pvInput_def, pvOutput_def,
      Fin.sum_univ_succ, hInAdj0, hInAdj1, hOutAdj0, hOutAdj1, hInAdj_ne, hOutAdj_ne,
      ce4Input, ce4Output, v', u', w'] <;> norm_num,
     fun i ↦ by fin_cases i <;> simp [hInAdj0, hInAdj1, v'],
     fun r ↦ by fin_cases r <;> simp [hOutAdj0, hOutAdj1, u']; norm_num⟩
  have hD' : IsTScDualFeasible Dadj 0 κ π' Q' P' := isTScDualFeasible_iff.mpr
    ⟨isPTDualFeasible_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_succ, hInAdj0, hInAdj1, hInAdj_ne,
        ce4Input, π', Q'] <;> norm_num,
       fun r ↦ by fin_cases r <;> simp [Fin.sum_univ_succ, hOutAdj0, hOutAdj1, hOutAdj_ne,
        ce4Output, π', P'] <;> norm_num,
       fun j ↦ by fin_cases j <;> simp [π'] <;> norm_num,
       fun i ↦ by fin_cases i <;> simp [Q'] <;> norm_num,
       fun r ↦ by fin_cases r <;> simp [P']; norm_num⟩,
     by simp [Fin.sum_univ_succ, π', κ]; norm_num⟩
  have heq' : tscObj Dadj 0 κ v' u' w' = tapObj 1 Q' P' := by
    simp [tscObj_def, tapObj_def, pvInput_def, pvOutput_def, Fin.sum_univ_succ,
      hInAdj0, hInAdj1, hOutAdj0, hOutAdj1, v', u', w', κ, Q', P']; norm_num
  have hTapPos : 0 < tapObj 1 Q' P' := by simp [tapObj_def, Fin.sum_univ_succ, Q', P']; norm_num
  have hObjPos : 0 < tscObj Dadj 0 κ v' u' w' := by linarith
  let γ' : ℝ := tapInputShare Q' P'
  have hγ' : γ' = 338 / 701 := by
    have hq : ∑ i, Q' i = 52 / 165 := by simp [Fin.sum_univ_succ, Q']; norm_num
    have hp : ∑ r, P' r = 22 / 65 := by simp [Fin.sum_univ_succ, P']
    have hsum : (∑ i, Q' i) + ∑ r, P' r ≠ 0 := by rw [hq, hp]; norm_num
    rw [show γ' = tapInputShare Q' P' from rfl, tapInputShare_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h hsum, hq, hp]; norm_num
  have hAvIn' : 0 < avInput Dadj v' γ' (κ * w') 0 := by
    rw [avInput_def, hγ', pvInput_def]
    simp [Fin.sum_univ_succ, hInAdj0, hInAdj1, v', κ, w']; norm_num
  have hEffLt : tscEfficiency Dadj v' u' γ' (κ * w') 0 < 1 := by
    rw [tscEfficiency_def, div_lt_one hAvIn']
    linarith [avInput_sub_avOutput_eq_tscObj Dadj 0 κ v' u' γ' w']
  exact ⟨ce4Matrix, 0, κ, v, u, w, π, Q, P, hxPos, hyPos, hPopt, hDopt, rfl,
    v', u', w', π', Q', P', tsc_primalOptimal_of_eq hP' hD' heq',
    tsc_dualOptimal_of_eq hP' hD' heq', hTapPos, hObjPos, hAvIn', hEffLt⟩

end TScThm4Erratum

/-! ### 4. Post-Analysis: Virtual Technology Set, RTvS, Interconnections & 2D Triangle -/

section PostAnalysis

section
variable {I R J : Type*} [Fintype I]
/-- Affected benchmark virtual input `abvInput`. -/
def tscBenchmarkAvInput (D : DecisionMatrix I R J) (o : J) (v : I → ℝ) (Q : I → ℝ)
    (γ ω : ℝ) : ℝ := (∑ i, v i * tscBenchmarkInput D o Q i) + (1 - γ) * ω
theorem tscBenchmarkAvInput_def (D : DecisionMatrix I R J) (o : J) (v : I → ℝ) (Q : I → ℝ)
    (γ ω : ℝ) :
    tscBenchmarkAvInput D o v Q γ ω = (∑ i, v i * tscBenchmarkInput D o Q i) + (1 - γ) * ω := rfl

/-- The printed denominator `α_o^{c★} - [-(1 - γ_o) ω_o^{c★}]` adds `(1 - γ_o) ω_o^{c★}` instead
of subtracting it, differing from `pvInput` whenever `(1 - γ_o) ω_o^{c★} ≠ 0`. -/
theorem literal_eq51_mismatch (D : DecisionMatrix I R J) (o : J) (v : I → ℝ)
    (γ ω : ℝ) (h : (1 - γ) * ω ≠ 0) :
    avInput D v γ ω o - (-(1 - γ) * ω) ≠ pvInput D v o := by
  rw [avInput_def]; intro heq; apply h; linarith
end

section
variable {I R J : Type*} [Fintype R]
/-- Affected benchmark virtual output `abvOutput`. -/
def tscBenchmarkAvOutput (D : DecisionMatrix I R J) (o : J) (u : R → ℝ) (P : R → ℝ)
    (γ ω : ℝ) : ℝ := (∑ r, u r * tscBenchmarkOutput D o P r) - γ * ω
theorem tscBenchmarkAvOutput_def (D : DecisionMatrix I R J) (o : J) (u : R → ℝ) (P : R → ℝ)
    (γ ω : ℝ) :
    tscBenchmarkAvOutput D o u P γ ω = (∑ r, u r * tscBenchmarkOutput D o P r) - γ * ω := rfl
end

section
variable {I R J : Type*} [Fintype I] [Fintype R]
/-- TSc virtual technology set `{(avInput j, avOutput j) | j ∈ J}`. -/
def tscVirtualTechSet (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ)
    (γ w : ℝ) : Set (ℝ × ℝ) := {p | ∃ j, p = (avInput D v γ w j, avOutput D u γ w j)}
theorem mem_tscVirtualTechSet_iff {D : DecisionMatrix I R J} {v : I → ℝ} {u : R → ℝ}
    {γ w : ℝ} {p : ℝ × ℝ} :
    p ∈ tscVirtualTechSet D v u γ w ↔ ∃ j, p = (avInput D v γ w j, avOutput D u γ w j) := .rfl

/-- Return-to-virtual-scale (RTvS) ratio `(abvOutput / avOutput) / (abvInput / avInput)`. -/
noncomputable def tscRTvS (D : DecisionMatrix I R J) (o : J) (v : I → ℝ) (u : R → ℝ)
    (Q : I → ℝ) (P : R → ℝ) (γ ω : ℝ) : ℝ :=
  (tscBenchmarkAvOutput D o u P γ ω / avOutput D u γ ω o) /
    (tscBenchmarkAvInput D o v Q γ ω / avInput D v γ ω o)
theorem tscRTvS_def (D : DecisionMatrix I R J) (o : J) (v : I → ℝ) (u : R → ℝ)
    (Q : I → ℝ) (P : R → ℝ) (γ ω : ℝ) :
    tscRTvS D o v u Q P γ ω = (tscBenchmarkAvOutput D o u P γ ω / avOutput D u γ ω o) /
      (tscBenchmarkAvInput D o v Q γ ω / avInput D v γ ω o) := rfl

/-- Input interconnection share `γ_{io}^Q = (1 - γ) * Q i / ∑ i', Q i'`. -/
noncomputable def inputInterconnectionShare (Q : I → ℝ) (γ : ℝ) (i : I) : ℝ :=
  (1 - γ) * Q i / ∑ i', Q i'
/-- Output interconnection share `γ_{ro}^P = γ * P r / ∑ r', P r'`. -/
noncomputable def outputInterconnectionShare (P : R → ℝ) (γ : ℝ) (r : R) : ℝ :=
  γ * P r / ∑ r', P r'
theorem inputInterconnectionShare_def (Q : I → ℝ) (γ : ℝ) (i : I) :
    inputInterconnectionShare Q γ i = (1 - γ) * Q i / ∑ i', Q i' := rfl
theorem outputInterconnectionShare_def (P : R → ℝ) (γ : ℝ) (r : R) :
    outputInterconnectionShare P γ r = γ * P r / ∑ r', P r' := rfl

/-- When `∑ i, Q i ≠ 0` and `∑ r, P r ≠ 0`, the TSc objective decomposes into criterion-wise
affected virtual prices with shares `γ_{io}^Q` and `γ_{ro}^P`. -/
theorem tscObj_eq_sum_interconnection (D : DecisionMatrix I R J) (o : J) (κ : ℝ)
    (v : I → ℝ) (u : R → ℝ) (w γ : ℝ) {Q : I → ℝ} {P : R → ℝ}
    (hQ : ∑ i, Q i ≠ 0) (hP : ∑ r, P r ≠ 0) :
    tscObj D o κ v u w =
      (∑ i, (v i * D.input i o + inputInterconnectionShare Q γ i * (κ * w))) -
      (∑ r, (u r * D.output r o - outputInterconnectionShare P γ r * (κ * w))) := by
  have hIn : (∑ i, inputInterconnectionShare Q γ i) = 1 - γ := by
    simp only [inputInterconnectionShare_def, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc, mul_inv_cancel₀ hQ, mul_one]
  have hOut : (∑ r, outputInterconnectionShare P γ r) = γ := by
    simp only [outputInterconnectionShare_def, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc, mul_inv_cancel₀ hP, mul_one]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    hIn, hOut, tscObj_def, pvInput_def, pvOutput_def]; ring

/-- 2D point `Kc = (avInput, avOutput)` in the post-analysis triangle. -/
noncomputable def tscPointK (D : DecisionMatrix I R J) (o : J) (v : I → ℝ) (u : R → ℝ)
    (γ ω : ℝ) : ℝ × ℝ := (avInput D v γ ω o, avOutput D u γ ω o)
/-- 2D anchor point `APc = ((1 - γ) * ω, -γ * ω)` in the post-analysis triangle. -/
def tscAnchorPoint (γ ω : ℝ) : ℝ × ℝ := ((1 - γ) * ω, -γ * ω)
/-- Vector `APc → Kc = (pvInput, pvOutput)` from the anchor point to `Kc`. -/
noncomputable def tscVectorAPToK (D : DecisionMatrix I R J) (o : J) (v : I → ℝ)
    (u : R → ℝ) : ℝ × ℝ := (pvInput D v o, pvOutput D u o)
/-- 2D slope `(q.2 - p.2) / (q.1 - p.1)` of the segment from `p` to `q`. -/
noncomputable def vecSlope (p q : ℝ × ℝ) : ℝ := (q.2 - p.2) / (q.1 - p.1)
theorem tscPointK_def (D : DecisionMatrix I R J) (o : J) (v : I → ℝ) (u : R → ℝ) (γ ω : ℝ) :
    tscPointK D o v u γ ω = (avInput D v γ ω o, avOutput D u γ ω o) := rfl
theorem tscAnchorPoint_def (γ ω : ℝ) : tscAnchorPoint γ ω = ((1 - γ) * ω, -γ * ω) := rfl
theorem tscVectorAPToK_def (D : DecisionMatrix I R J) (o : J) (v : I → ℝ) (u : R → ℝ) :
    tscVectorAPToK D o v u = (pvInput D v o, pvOutput D u o) := rfl
theorem vecSlope_def (p q : ℝ × ℝ) : vecSlope p q = (q.2 - p.2) / (q.1 - p.1) := rfl

/-- **2D Triangle Decomposition**: vector addition `tscPointK = tscAnchorPoint + tscVectorAPToK`
and slope formulas for `O → Kc`, `O → APc`, and `APc → Kc`. -/
theorem tsc_triangle_decomposition (D : DecisionMatrix I R J) (o : J) (v : I → ℝ)
    (u : R → ℝ) (γ ω : ℝ) :
    tscPointK D o v u γ ω = tscAnchorPoint γ ω + tscVectorAPToK D o v u ∧
      vecSlope (0, 0) (tscPointK D o v u γ ω) = tscEfficiency D v u γ ω o ∧
      vecSlope (0, 0) (tscAnchorPoint γ ω) = (-γ * ω) / ((1 - γ) * ω) ∧
      vecSlope (tscAnchorPoint γ ω) (tscPointK D o v u γ ω) =
        pvOutput D u o / pvInput D v o :=
  ⟨by ext <;> simp only [Prod.fst_add, Prod.snd_add, tscPointK_def, tscAnchorPoint_def,
      tscVectorAPToK_def, avInput_def, avOutput_def] <;> ring,
   by simp [vecSlope_def, tscPointK_def, tscEfficiency_def],
   by simp [vecSlope_def, tscAnchorPoint_def],
   by simp only [vecSlope_def, tscAnchorPoint_def, tscPointK_def, avInput_def, avOutput_def]
      ring_nf⟩
end

section
variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]
/-- By TSc complementary slackness, the benchmark lies on the Efficiency Equator
`abvInput = abvOutput`. -/
theorem tscBenchmarkAvInput_eq_tscBenchmarkAvOutput {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsTScPrimalOptimal D o κ τ v u w) (hD : IsTScDualOptimal D o κ τ π Q P) (γ : ℝ) :
    tscBenchmarkAvInput D o v Q γ (κ * w) = tscBenchmarkAvOutput D o u P γ (κ * w) := by
  rw [tscBenchmarkAvInput_def, tscBenchmarkAvOutput_def]
  linarith [tsc_adjusted_target_zero_gap hP hD]

variable [Nonempty I] [Nonempty R]

/-- Under `[Nonempty I] [Nonempty R]`, `0 < τ`, and `0 ≤ γ ≤ 1`, the benchmark affected virtual
input `tscBenchmarkAvInput D o v Q γ (κ * w)` at any optimal TSc pair is strictly positive. -/
theorem tscBenchmarkAvInput_pos_of_optimal {D : DecisionMatrix I R J} {o : J} {κ τ γ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hτ : 0 < τ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hP : IsTScPrimalOptimal D o κ τ v u w) (hD : IsTScDualOptimal D o κ τ π Q P) :
    0 < tscBenchmarkAvInput D o v Q γ (κ * w) := by
  have hκ : 0 < κ := pos_of_isTScDualFeasible hD.feasible
  obtain ⟨hv, hu⟩ := tsc_price_pos hτ hP.feasible
  obtain ⟨hx, hy⟩ := tscBenchmark_pos hκ hD.feasible
  have hsumX : 0 < ∑ i, v i * tscBenchmarkInput D o Q i :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hv i) (hx i)) Finset.univ_nonempty
  have hsumY : 0 < ∑ r, u r * tscBenchmarkOutput D o P r :=
    Finset.sum_pos (fun r _ ↦ mul_pos (hu r) (hy r)) Finset.univ_nonempty
  rcases le_or_gt 0 w with hw | hw
  · have h1 : 0 ≤ (1 - γ) * (κ * w) :=
      mul_nonneg (sub_nonneg.mpr hγ1) (mul_nonneg hκ.le hw)
    rw [tscBenchmarkAvInput_def]; linarith
  · have h2 : γ * (κ * w) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hγ0 (mul_nonpos_of_nonneg_of_nonpos hκ.le hw.le)
    rw [tscBenchmarkAvInput_eq_tscBenchmarkAvOutput hP hD γ, tscBenchmarkAvOutput_def]
    linarith

/-- For any optimal TSc primal–dual pair at `0 < τ` and `0 ≤ γ ≤ 1` with `avOutput ≠ 0`,
`tscRTvS` equals `(tscEfficiency)⁻¹`. -/
theorem tscRTvS_eq_inv_tscEfficiency {D : DecisionMatrix I R J} {o : J} {κ τ γ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hτ : 0 < τ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hP : IsTScPrimalOptimal D o κ τ v u w) (hD : IsTScDualOptimal D o κ τ π Q P)
    (hOut : avOutput D u γ (κ * w) o ≠ 0) :
    tscRTvS D o v u Q P γ (κ * w) = (tscEfficiency D v u γ (κ * w) o)⁻¹ := by
  have hB : tscBenchmarkAvInput D o v Q γ (κ * w) ≠ 0 :=
    (tscBenchmarkAvInput_pos_of_optimal hτ hγ0 hγ1 hP hD).ne'
  have hIn : avInput D v γ (κ * w) o ≠ 0 :=
    (avInput_pos_of_isTScFeasible hτ hγ0 hγ1 hP.feasible hD.feasible).ne'
  rw [tscRTvS_def, ← tscBenchmarkAvInput_eq_tscBenchmarkAvOutput hP hD γ, tscEfficiency_def]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [div_mul_eq_mul_div, div_mul_div_cancel₀ hOut, div_self (div_ne_zero hB hIn)]
end

end PostAnalysis

/-! ### 5. VRS Additive DEA Equivalence and Boundedness -/

section VRSAdditiveDEA

section
variable {I R J : Type*} [Fintype J]
/-- `IsVRSAdditiveDEAFeasible D o π sx sy` holds iff
`(π, fun i ↦ sx i / D.input i o, fun r ↦ sy r / D.output r o)` is TSc dual feasible at `κ = 1`. -/
theorem vrsAdditiveDEA_equiv_tscDual_one {D : DecisionMatrix I R J} {o : J}
    {π : J → ℝ} {sx : I → ℝ} {sy : R → ℝ} :
    IsVRSAdditiveDEAFeasible D o π sx sy ↔
      IsTScDualFeasible D o 1 π (fun i ↦ sx i / D.input i o)
        (fun r ↦ sy r / D.output r o) := by
  rw [isVRSAdditiveDEAFeasible_iff, isCRSAdditiveDEAFeasible_iff, isTScDualFeasible_iff,
    isPTDualFeasible_iff]
  constructor
  · rintro ⟨⟨hi, hr, hπ, hsx, hsy⟩, hsum⟩
    refine ⟨⟨fun i ↦ ?_, fun r ↦ ?_, hπ, fun i ↦ div_nonneg (hsx i) (D.input_nonneg i o),
      fun r ↦ div_nonneg (hsy r) (D.output_nonneg r o)⟩, hsum⟩
    · rw [div_mul_cancel₀ _ (D.input_ne_zero i o)]; exact hi i
    · rw [div_mul_cancel₀ _ (D.output_ne_zero r o)]; exact hr r
  · rintro ⟨⟨hi, hr, hπ, hQ, hP⟩, hsum⟩
    refine ⟨⟨fun i ↦ ?_, fun r ↦ ?_, hπ, fun i ↦ ?_, fun r ↦ ?_⟩, hsum⟩
    · have hi' := hi i; rwa [div_mul_cancel₀ _ (D.input_ne_zero i o)] at hi'
    · have hr' := hr r; rwa [div_mul_cancel₀ _ (D.output_ne_zero r o)] at hr'
    · have := mul_nonneg (hQ i) (D.input_nonneg i o)
      rwa [div_mul_cancel₀ _ (D.input_ne_zero i o)] at this
    · have := mul_nonneg (hP r) (D.output_nonneg r o)
      rwa [div_mul_cancel₀ _ (D.output_ne_zero r o)] at this
end

section
variable {I R J : Type*} [Fintype I] [Fintype R]
/-- With goal weights `bx i = τ / D.input i o` and `by_ r = τ / D.output r o`, VRS Additive DEA
multiplier feasibility coincides with `IsTScPrimalFeasible D o τ v u σ`. -/
theorem vrsAdditiveDEAMultiplier_equiv_tscPrimal_one {D : DecisionMatrix I R J} {o : J}
    {τ : ℝ} {v : I → ℝ} {u : R → ℝ} {σ : ℝ} :
    IsVRSAdditiveDEAMultiplierFeasible D (fun i ↦ τ / D.input i o)
        (fun r ↦ τ / D.output r o) v u σ ↔ IsTScPrimalFeasible D o τ v u σ := by
  rw [isVRSAdditiveDEAMultiplierFeasible_iff, isTScPrimalFeasible_iff]
  refine and_congr (forall_congr' fun j ↦ by rw [tscVirtualGap_def])
    (and_congr (forall_congr' fun i ↦ by rw [div_le_iff₀ (D.input_pos i o), mul_comm])
      (forall_congr' fun r ↦ by rw [div_le_iff₀ (D.output_pos r o), mul_comm]))
end

section
variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]
/-- For any positive `DecisionMatrix` and any `τ : ℝ`, the TSc model at `κ = 1` (equivalently VRS
Additive DEA with `bx i = τ / D.input i o` and `by_ r = τ / D.output r o`) is feasible, bounded,
and admits optimal multiplier and envelopment solutions attaining zero duality gap. -/
theorem exists_vrsAdditiveDEA_optimal (D : DecisionMatrix I R J) (o : J) (τ : ℝ) :
    ∃ (v : I → ℝ) (u : R → ℝ) (σ : ℝ) (lam : J → ℝ) (sx : I → ℝ) (sy : R → ℝ),
      IsVRSAdditiveDEAMultiplierFeasible D (fun i ↦ τ / D.input i o)
        (fun r ↦ τ / D.output r o) v u σ ∧ IsVRSAdditiveDEAFeasible D o lam sx sy ∧
      tscObj D o 1 v u σ =
        additiveDEAObj (fun i ↦ τ / D.input i o) (fun r ↦ τ / D.output r o) sx sy ∧
      (∀ v' u' σ', IsVRSAdditiveDEAMultiplierFeasible D (fun i ↦ τ / D.input i o)
          (fun r ↦ τ / D.output r o) v' u' σ' → tscObj D o 1 v u σ ≤ tscObj D o 1 v' u' σ') ∧
      (∀ lam' sx' sy', IsVRSAdditiveDEAFeasible D o lam' sx' sy' →
        additiveDEAObj (fun i ↦ τ / D.input i o) (fun r ↦ τ / D.output r o) sx' sy' ≤
          additiveDEAObj (fun i ↦ τ / D.input i o) (fun r ↦ τ / D.output r o) sx sy) := by
  classical
  have hDualFeas : IsTScDualFeasible D o 1 (Pi.single o 1) 0 0 := isTScDualFeasible_iff.mpr
    ⟨isPTDualFeasible_iff.mpr ⟨fun i ↦ by simp [Pi.single_apply],
      fun r ↦ by simp [Pi.single_apply], fun j ↦ by by_cases hj : j = o <;> simp [hj],
      fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩, by simp [Pi.single_apply]⟩
  obtain ⟨v, u, σ, lam, Q, P, hPopt, hDopt, hEq⟩ :=
    exists_tscPrimalOptimal_and_tscDualOptimal (D := D) (o := o) (κ := 1) (τ := τ)
      ⟨Pi.single o 1, 0, 0, hDualFeas⟩
  let sx : I → ℝ := fun i ↦ Q i * D.input i o
  let sy : R → ℝ := fun r ↦ P r * D.output r o
  have hQeq : Q = fun i ↦ sx i / D.input i o :=
    funext fun i ↦ (mul_div_cancel_right₀ (Q i) (D.input_ne_zero i o)).symm
  have hPeq : P = fun r ↦ sy r / D.output r o :=
    funext fun r ↦ (mul_div_cancel_right₀ (P r) (D.output_ne_zero r o)).symm
  have hDEA : IsVRSAdditiveDEAFeasible D o lam sx sy := by
    rw [vrsAdditiveDEA_equiv_tscDual_one, ← hQeq, ← hPeq]; exact hDopt.feasible
  have hObjEq : additiveDEAObj (fun i ↦ τ / D.input i o) (fun r ↦ τ / D.output r o) sx sy =
      tapObj τ Q P := by
    rw [additiveDEAObj_def, tapObj_def]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [sx]; field_simp [D.input_ne_zero i o]
    · exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [sy]; field_simp [D.output_ne_zero r o]
  refine ⟨v, u, σ, lam, sx, sy, vrsAdditiveDEAMultiplier_equiv_tscPrimal_one.mpr hPopt.feasible,
    hDEA, hEq.trans hObjEq.symm,
    fun v' u' σ' hM' ↦ hPopt.le_obj (vrsAdditiveDEAMultiplier_equiv_tscPrimal_one.mp hM'),
    fun lam' sx' sy' hD' ↦ ?_⟩
  have hle := hDopt.le_tapObj (vrsAdditiveDEA_equiv_tscDual_one.mp hD')
  have hObjEq' : additiveDEAObj (fun i ↦ τ / D.input i o) (fun r ↦ τ / D.output r o) sx' sy' =
      tapObj τ (fun i ↦ sx' i / D.input i o) (fun r ↦ sy' r / D.output r o) := by
    rw [additiveDEAObj_def, tapObj_def]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by field_simp [D.input_ne_zero i o]
    · exact Finset.sum_congr rfl fun r _ ↦ by field_simp [D.output_ne_zero r o]
  linarith
end

end VRSAdditiveDEA

end Papers.arxiv_2406_06090.VirtualGapAnalysis
