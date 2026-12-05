module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dohun Kim, Minyoung Kim, Sarah Meng Li,
   Michele Mosca, "Improving the Fidelity of CNOT Circuits on NISQ Hardware", arXiv:2405.19891
   (v1), https://arxiv.org/abs/2405.19891. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19891.AverageGateFidelity
public import Papers.arxiv_2405_19891.BenchmarkMetrics

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reliability, Fidelity Bounds, and Cost Functions for Noisy CNOT Circuits

Formalization in Lean 4 under standard Lean axioms of Section 3 (`scripts/3-costfunc.tex`) and
Appendix A (`T1`, `T2`, `scripts/8-0-proof.tex`) of Dohun Kim, Minyoung Kim, Sarah Meng Li, and
Michele Mosca, "Improving the Fidelity of CNOT Circuits on NISQ Hardware" (`arXiv:2405.19891v1`).

## Main declarations

- **Error probability & general cost**: `errorProb`, `avgGateFidelity_nonneg`,
  `avgGateFidelity_le_one`, `errorProb_bounds`, `trace_superoperator_div_card_sq`,
  `noisyGateCost`, `noisyGateCost_eq_failureRateCost`, `noisyGateCost_bounds`.
- **Parallel & consecutive Clifford channels**: `avgGateFidelity_tensor`,
  `avgGateFidelity_parallel_unitary`, `clifford_push_unitary_right`,
  `consecutive_clifford_channel_push`, `errorProb_cliffordConj`, `composeNoisyCliffordGates`,
  `composeNoisyCliffordGates_push`, `avgGateFidelity_comp_eq_trace_mul`,
  `avgGateFidelity_consecutive_clifford`, `trace_superoperator_mul_eq`.
- **Bounds & consecutive fidelity approximation**: `pauliChannel_one_sub_prob_zero`,
  `trace_one_sub_superoperator_mul_pauliChannel`, `uniformPauliChannel`,
  `uniform_pauli_overlap_eq`, `trace_one_sub_superoperator_mul_bounds`, `singlePauliChannel`,
  `trace_one_sub_superoperator_mul_lower_sharp`, `trace_one_sub_superoperator_mul_upper_sharp`,
  `avgGateFidelity_comp_pauliChannel_tight_bounds`, `avgGateFidelity_comp_pauliChannel_approx`.
- **Noisy CNOT circuit cost**: `errorProb_noisyCNOT_tensor_idle`, `PauliChannel.liftTwoQubit`,
  `errorProb_liftTwoQubit`, `avgGateFidelity_two_noisy_cnot_channels_approx`,
  `avgGateFidelity_two_noisy_cnot_approx`, `noisyCNOTCircuitCost`,
  `composeNoisyCNOTCircuit_push_and_cost`, `hardwareCNOTCircuitCost`,
  `hardwareCNOTCircuitCost_bounds`, `ibmNairobi_hardwareCNOTCircuitCost_bounds`,
  `ibmGuadalupe_hardwareCNOTCircuitCost_bounds`, `ibmCairo_hardwareCNOTCircuitCost_bounds`.

## Source correspondence

Corresponds to `scripts/3-costfunc.tex` (`def: error prob and agf`, `def:cost function`,
`eqn:trace and epsilon intermediate`, `fig:ParallelE`, `lem:average fidelity parallel`,
`lem:push`, `fig:ConsecutiveE2`, `rmk: m horizontal channels`, `cor:first form fidelity Ec`,
`lem:superoperator`, `lem:bound`, `lem:approximate fidelity`, `cor:one noisy cnot`,
`cor:two channels agf`, `def:generalization`, `rem:range of alpha`) and `scripts/8-0-proof.tex`
(`T1`, `T2`).

## Formalization Notes

None beyond `\label{rem:range of alpha}` at $n \le 2$, recorded in `BenchmarkMetrics.lean`.
-/

public section
open MeasureTheory
open scoped ComplexOrder Kronecker Matrix MatrixOrder
namespace Papers.arxiv_2405_19891

/-! ### Private Algebraic and Matrix Helpers -/
section Helpers
private lemma norm_trace_sq_le_card_mul_trace_conjTranspose_mul {d : Type*} [Fintype d]
    (M : Matrix d d ℂ) : ‖M.trace‖ ^ 2 ≤ (Fintype.card d : ℝ) * (Mᴴ * M).trace.re := by
  have htr : ‖M.trace‖ ≤ ∑ i : d, ‖M i i‖ := by
    simpa [Matrix.trace] using norm_sum_le (Finset.univ : Finset d) fun i ↦ M i i
  have h0 : 0 ≤ ∑ i : d, ∑ j : d, (‖M i i‖ - ‖M j j‖) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ i : d, ∑ j : d, (‖M i i‖ - ‖M j j‖) ^ 2) =
      2 * ((Fintype.card d : ℝ) * ∑ i : d, ‖M i i‖ ^ 2 - (∑ i : d, ‖M i i‖) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  have hdiag : (∑ i : d, ‖M i i‖ ^ 2) ≤ (Mᴴ * M).trace.re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [← Complex.normSq_eq_norm_sq]
    refine (Finset.single_le_sum (f := fun j ↦ (Mᴴ i j * M j i).re) (fun j _ ↦ ?_)
      (Finset.mem_univ i)).trans_eq' ?_ <;>
      rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj,
        Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  exact (pow_le_pow_left₀ (norm_nonneg _) htr 2).trans ((by linarith :
    (∑ i : d, ‖M i i‖) ^ 2 ≤ _).trans (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg _)))

private lemma kronecker_mem_unitaryGroup {d₀ d₁ : Type*}
    [Fintype d₀] [DecidableEq d₀] [Fintype d₁] [DecidableEq d₁]
    {U₀ : Matrix d₀ d₀ ℂ} {U₁ : Matrix d₁ d₁ ℂ}
    (hU₀ : U₀ ∈ Matrix.unitaryGroup d₀ ℂ) (hU₁ : U₁ ∈ Matrix.unitaryGroup d₁ ℂ) :
    U₀ ⊗ₖ U₁ ∈ Matrix.unitaryGroup (d₀ × d₁) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.mp hU₀, Matrix.mem_unitaryGroup_iff.mp hU₁,
    Matrix.one_kronecker_one]

private lemma card_qubitSpace (n : ℕ) : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 ^ n : ℝ) := by
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
end Helpers

/-! ### 1. Error Probability, Fidelity Bounds, and General Circuit Cost -/
section ErrorProbAndCost
/-- Error probability `Prob(E) = 1 - F_{avg}(1, E)` of a channel relative to `1`. -/
noncomputable def errorProb {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (E : KrausChannel d) : ℝ := 1 - avgGateFidelity 1 E
theorem errorProb_def {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (E : KrausChannel d) : errorProb E = 1 - avgGateFidelity 1 E := by rfl
@[simp] theorem errorProb_eq_gateErrorRate {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (E : KrausChannel d) : errorProb E = gateErrorRate 1 E := by
  rw [errorProb_def, gateErrorRate_def]
/-- Channels with identical matrix actions have equal `errorProb`. -/
theorem errorProb_congr {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {E₁ E₂ : KrausChannel d} (h : ∀ ρ : Matrix d d ℂ, E₁.apply ρ = E₂.apply ρ) :
    errorProb E₁ = errorProb E₂ := by rw [errorProb_def, errorProb_def, avgGateFidelity_congr 1 h]
/-- The identity channel has zero error probability. -/
theorem errorProb_id (d : Type*) [Fintype d] [DecidableEq d] [Nonempty d] :
    errorProb (KrausChannel.id d) = 0 := by
  rw [errorProb_def, avgGateFidelity_one_eq_trace_superoperator (KrausChannel.isValid_id d),
    superoperator_id, Matrix.trace_one, Complex.natCast_re, Fintype.card_prod, Nat.cast_mul]
  have hd : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd1 : (Fintype.card d : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hd, hd1]; ring
/-- Nonnegativity of process fidelity `0 ≤ processFidelity U E`. -/
theorem processFidelity_nonneg {d : Type*} [Fintype d] (U : Matrix d d ℂ) (E : KrausChannel d) :
    0 ≤ processFidelity U E := by
  rw [processFidelity_def]
  exact List.sum_nonneg fun _ h ↦ by rcases List.mem_map.mp h with ⟨_, _, rfl⟩; exact sq_nonneg _
/-- Upper bound `processFidelity 1 E ≤ 1` for any valid quantum channel `E`. -/
theorem processFidelity_one_le_one {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {E : KrausChannel d} (hE : E.IsValid) : processFidelity 1 E ≤ 1 := by
  have hd_pos : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∀ l : List (Matrix d d ℂ),
      (l.map fun M ↦ ‖(1ᴴ * M).trace / (Fintype.card d : ℂ)‖ ^ 2).sum ≤
        ((l.map fun M ↦ Mᴴ * M).sum).trace.re / (Fintype.card d : ℝ) := fun l ↦ by
    induction l with
    | nil => simp
    | cons M t ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.trace_add, Complex.add_re, add_div,
        Matrix.conjTranspose_one, Matrix.one_mul, norm_div, Complex.norm_natCast, div_pow] at ih ⊢
      exact add_le_add ((div_le_div_of_nonneg_right
        (norm_trace_sq_le_card_mul_trace_conjTranspose_mul M) (by positivity)).trans_eq
        (by rw [sq, mul_div_mul_left _ _ hd_pos.ne'])) ih
  have h := hsum E.kraus
  rwa [(KrausChannel.isValid_iff E).mp hE, Matrix.trace_one, Complex.natCast_re,
    div_self hd_pos.ne', ← processFidelity_def] at h
private lemma unitary_conjTranspose_comp_isValid {d : Type*} [Fintype d] [DecidableEq d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) {E : KrausChannel d} (hE : E.IsValid) :
    ((KrausChannel.ofUnitary Uᴴ).comp E).IsValid := KrausChannel.isValid_comp
  (KrausChannel.isValid_ofUnitary
    (by rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU))
  hE
/-- Upper bound `processFidelity U E ≤ 1` for unitary `U` and valid `E`. -/
theorem processFidelity_le_one {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) {E : KrausChannel d} (hE : E.IsValid) :
    processFidelity U E ≤ 1 := by
  rw [processFidelity_eq_one]
  exact processFidelity_one_le_one (unitary_conjTranspose_comp_isValid hU hE)
/-- Nonnegativity of Haar-averaged gate fidelity `0 ≤ avgGateFidelity U E`. -/
theorem avgGateFidelity_nonneg {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (U : Matrix d d ℂ) (E : KrausChannel d) : 0 ≤ avgGateFidelity U E := by
  rw [avgGateFidelity_def]
  exact integral_nonneg fun _ ↦ by rw [gateFidelity_def]; exact stateFidelity_nonneg _ _
/-- Sub-unit upper bound `avgGateFidelity U E ≤ 1` for unitary `U` and valid channel `E`. -/
theorem avgGateFidelity_le_one {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) {E : KrausChannel d} (hE : E.IsValid) :
    avgGateFidelity U E ≤ 1 := by
  have hE' := unitary_conjTranspose_comp_isValid hU hE
  rw [avgGateFidelity_eq_one hU E, avgGateFidelity_one_eq_horodecki_nielsen hE',
    div_le_one (by positivity)]
  nlinarith [processFidelity_one_le_one hE', (Nat.cast_nonneg (Fintype.card d) : (0 : ℝ) ≤ _)]
/-- Nonnegativity `0 ≤ errorProb E` for any valid quantum channel `E`. -/
theorem errorProb_nonneg {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {E : KrausChannel d} (hE : E.IsValid) : 0 ≤ errorProb E := by
  rw [errorProb_def]; linarith [avgGateFidelity_le_one (one_mem (Matrix.unitaryGroup d ℂ)) hE]
/-- Upper bound `errorProb E ≤ 1` for any quantum channel `E`. -/
theorem errorProb_le_one {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (E : KrausChannel d) : errorProb E ≤ 1 := by
  rw [errorProb_def]; linarith [avgGateFidelity_nonneg 1 E]
/-- `[0, 1]` range bounds `0 ≤ errorProb E ∧ errorProb E ≤ 1` for valid `E`. -/
theorem errorProb_bounds {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {E : KrausChannel d} (hE : E.IsValid) : 0 ≤ errorProb E ∧ errorProb E ≤ 1 :=
  ⟨errorProb_nonneg hE, errorProb_le_one E⟩
/-- Normalized superoperator trace identity `Re Tr[S_E] / d^2 = 1 - ((d+1)/d) errorProb E`. -/
theorem trace_superoperator_div_card_sq {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {E : KrausChannel d} (hE : E.IsValid) :
    (superoperator E).trace.re / (Fintype.card d : ℝ) ^ 2 =
      1 - ((Fintype.card d : ℝ) + 1) / (Fintype.card d : ℝ) * errorProb E := by
  rw [errorProb_def, avgGateFidelity_one_eq_trace_superoperator hE]
  have hd : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd1 : (Fintype.card d : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hd, hd1]; ring
/-- Unnormalized superoperator trace formula `Re Tr[S_E] = d(d + 1)(1 - errorProb E) - d`. -/
theorem trace_superoperator_re_eq {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {E : KrausChannel d} (hE : E.IsValid) :
    (superoperator E).trace.re = (Fintype.card d : ℝ) *
      ((Fintype.card d : ℝ) + 1) * (1 - errorProb E) - (Fintype.card d : ℝ) := by
  have hd : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [(div_eq_iff (pow_ne_zero 2 hd)).mp (trace_superoperator_div_card_sq hE)]
  field_simp [hd]; ring
/-- General multi-gate circuit cost function `Cost(C) = 1 - ∏_i (1 - p_i)`. -/
def noisyGateCost (probs : List ℝ) : ℝ := 1 - (probs.map fun p ↦ 1 - p).prod
theorem noisyGateCost_def (probs : List ℝ) :
    noisyGateCost probs = 1 - (probs.map fun p ↦ 1 - p).prod := by rfl
@[simp] theorem noisyGateCost_eq_failureRateCost (probs : List ℝ) :
    noisyGateCost probs = failureRateCost probs := by rw [noisyGateCost_def, failureRateCost_def]
/-- Cost of an empty gate list under `noisyGateCost` is `0`. -/
theorem noisyGateCost_nil : noisyGateCost [] = 0 := by simp
/-- `[0, 1]` range bounds for `noisyGateCost probs` when all probabilities lie in `[0, 1]`. -/
theorem noisyGateCost_bounds {probs : List ℝ} (hprobs : ∀ p ∈ probs, 0 ≤ p ∧ p ≤ 1) :
    0 ≤ noisyGateCost probs ∧ noisyGateCost probs ≤ 1 := by
  have hprod : 0 ≤ (probs.map fun p ↦ 1 - p).prod ∧ (probs.map fun p ↦ 1 - p).prod ≤ 1 := by
    induction probs with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨hp0, hp1⟩ := hprobs p List.mem_cons_self
      obtain ⟨ih0, ih1⟩ := ih fun q hq ↦ hprobs q (List.mem_cons_of_mem p hq)
      simp only [List.map_cons, List.prod_cons]; exact ⟨mul_nonneg (by linarith) ih0, by nlinarith⟩
  rw [noisyGateCost_def]; exact ⟨by linarith, by linarith⟩
end ErrorProbAndCost

/-! ### 2. Parallel Error Channels -/
section ParallelErrorChannel
/-- Average gate fidelity of a parallel tensor-product channel `E₀.tensor E₁`. -/
theorem avgGateFidelity_tensor {d₀ d₁ : Type*} [Fintype d₀] [DecidableEq d₀] [Nonempty d₀]
    [Fintype d₁] [DecidableEq d₁] [Nonempty d₁] {E₀ : KrausChannel d₀} {E₁ : KrausChannel d₁}
    (hE₀ : E₀.IsValid) (hE₁ : E₁.IsValid) :
    avgGateFidelity 1 (E₀.tensor E₁) =
      1 - errorProb E₀ - errorProb E₁ + errorProb E₀ * errorProb E₁ +
        ((1 - (Fintype.card d₁ : ℝ)) * errorProb E₀ + (1 - (Fintype.card d₀ : ℝ)) * errorProb E₁ +
          ((Fintype.card d₀ : ℝ) + (Fintype.card d₁ : ℝ)) * errorProb E₀ * errorProb E₁) /
          ((Fintype.card d₀ : ℝ) * (Fintype.card d₁ : ℝ) + 1) := by
  let D₀ : ℝ := Fintype.card d₀; let D₁ : ℝ := Fintype.card d₁
  have hD₀ : D₀ ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hD₁ : D₁ ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hD₀₁ : D₀ * D₁ + 1 ≠ 0 := by positivity
  have htr_re : (superoperator (E₀.tensor E₁)).trace.re =
      (superoperator E₀).trace.re * (superoperator E₁).trace.re := by
    have hc := trace_superoperator_tensor E₀ E₁
    rw [trace_superoperator_eq_ofReal_re E₀, trace_superoperator_eq_ofReal_re E₁,
      ← Complex.ofReal_mul] at hc
    exact (congrArg Complex.re hc).trans (Complex.ofReal_re _)
  rw [avgGateFidelity_one_eq_trace_superoperator (KrausChannel.isValid_tensor hE₀ hE₁), htr_re,
    Fintype.card_prod, Nat.cast_mul]
  change (superoperator E₀).trace.re * (superoperator E₁).trace.re / (D₀ * D₁ * (D₀ * D₁ + 1)) +
      1 / (D₀ * D₁ + 1) = _
  rw [(div_eq_iff (pow_ne_zero 2 hD₀)).mp (trace_superoperator_div_card_sq hE₀),
    (div_eq_iff (pow_ne_zero 2 hD₁)).mp (trace_superoperator_div_card_sq hE₁)]
  field_simp [hD₀, hD₁, hD₀₁]; ring
/-- Left-composing a noise channel `E` with unitary `U` preserves fidelity relative to `U`. -/
theorem avgGateFidelity_ofUnitary_comp {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) (E : KrausChannel d) :
    avgGateFidelity U ((KrausChannel.ofUnitary U).comp E) = avgGateFidelity 1 E := by
  have hunit : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU
  rw [avgGateFidelity_eq_one hU]; refine avgGateFidelity_congr 1 fun ρ ↦ ?_
  simp only [KrausChannel.apply_comp, KrausChannel.apply_ofUnitary,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hunit, Matrix.one_mul, Matrix.mul_one]
/-- Parallel channel followed by `U₀ ⊗ₖ U₁` has fidelity `avgGateFidelity 1 (E₀.tensor E₁)`. -/
theorem avgGateFidelity_parallel_unitary {d₀ d₁ : Type*}
    [Fintype d₀] [DecidableEq d₀] [Nonempty d₀] [Fintype d₁] [DecidableEq d₁] [Nonempty d₁]
    {U₀ : Matrix d₀ d₀ ℂ} {U₁ : Matrix d₁ d₁ ℂ}
    (hU₀ : U₀ ∈ Matrix.unitaryGroup d₀ ℂ) (hU₁ : U₁ ∈ Matrix.unitaryGroup d₁ ℂ)
    (E₀ : KrausChannel d₀) (E₁ : KrausChannel d₁) :
    avgGateFidelity (U₀ ⊗ₖ U₁)
      (((KrausChannel.ofUnitary U₀).comp E₀).tensor ((KrausChannel.ofUnitary U₁).comp E₁)) =
      avgGateFidelity 1 (E₀.tensor E₁) := by
  have hkraus :
      (((KrausChannel.ofUnitary U₀).comp E₀).tensor ((KrausChannel.ofUnitary U₁).comp E₁)) =
        (KrausChannel.ofUnitary (U₀ ⊗ₖ U₁)).comp (E₀.tensor E₁) := by
    ext : 1; simp [KrausChannel.kraus_tensor, KrausChannel.kraus_comp,
      KrausChannel.kraus_ofUnitary, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def,
      Matrix.mul_kronecker_mul]
  rw [hkraus, avgGateFidelity_ofUnitary_comp (kronecker_mem_unitaryGroup hU₀ hU₁)]
end ParallelErrorChannel

/-! ### 3. Consecutive Clifford Error Channels and Superoperator Decomposition -/
section ConsecutiveErrorChannel
/-- Pushing an ideal Clifford unitary `U` right past a valid Pauli channel `P`. -/
theorem clifford_push_unitary_right {n : ℕ} (U : cliffordGroup n) {P : PauliChannel n}
    (hP : P.IsValid) (ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    (P.toKrausChannel.comp (KrausChannel.ofUnitary U.1.1)).apply ρ =
      ((KrausChannel.ofUnitary U.1.1).comp (P.cliffordConj U⁻¹).toKrausChannel).apply ρ := by
  have hunit₁ : U.1.1 * U.1.1ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp U.1.2
  have hunit₂ : U.1.1ᴴ * U.1.1 = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp U.1.2
  have hconj := P.toKrausChannel_cliffordConj_apply U⁻¹ hP (U.1.1 * ρ * U.1.1ᴴ)
  simp only [KrausChannel.apply_comp, KrausChannel.apply_ofUnitary,
    Matrix.conjTranspose_conjTranspose,
    show (U⁻¹ : cliffordGroup n).1.1 = U.1.1ᴴ from rfl] at hconj ⊢
  rw [show U.1.1ᴴ * (U.1.1 * ρ * U.1.1ᴴ) * U.1.1 = ρ by
    calc U.1.1ᴴ * (U.1.1 * ρ * U.1.1ᴴ) * U.1.1
        = (U.1.1ᴴ * U.1.1) * ρ * (U.1.1ᴴ * U.1.1) := by simp only [Matrix.mul_assoc]
      _ = ρ := by rw [hunit₂, Matrix.one_mul, Matrix.mul_one]] at hconj
  calc P.toKrausChannel.apply (U.1.1 * ρ * U.1.1ᴴ)
      = (U.1.1 * U.1.1ᴴ) * P.toKrausChannel.apply (U.1.1 * ρ * U.1.1ᴴ) * (U.1.1 * U.1.1ᴴ) := by
          rw [hunit₁, Matrix.one_mul, Matrix.mul_one]
    _ = U.1.1 * (U.1.1ᴴ * P.toKrausChannel.apply (U.1.1 * ρ * U.1.1ᴴ) * U.1.1) * U.1.1ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U.1.1 * (P.cliffordConj U⁻¹).toKrausChannel.apply ρ * U.1.1ᴴ := by rw [hconj]
/-- Pushing all ideal Clifford unitaries to the end of a two-gate noisy Clifford circuit. -/
theorem consecutive_clifford_channel_push_all_unitaries {n : ℕ} (U₀ U₁ : cliffordGroup n)
    {P₀ P₁ : PauliChannel n} (hP₁ : P₁.IsValid)
    (ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    ((KrausChannel.ofUnitary U₁.1.1).comp
      (P₁.toKrausChannel.comp ((KrausChannel.ofUnitary U₀.1.1).comp P₀.toKrausChannel))).apply ρ =
    ((KrausChannel.ofUnitary (U₁ * U₀).1.1).comp
      (((P₁.cliffordConj U₀⁻¹).toKrausChannel).comp P₀.toKrausChannel)).apply ρ := by
  simp only [KrausChannel.apply_comp]
  rw [← KrausChannel.apply_comp P₁.toKrausChannel (KrausChannel.ofUnitary U₀.1.1),
    clifford_push_unitary_right U₀ hP₁, KrausChannel.apply_comp]
  simp only [KrausChannel.apply_ofUnitary, show (U₁ * U₀).1.1 = U₁.1.1 * U₀.1.1 from rfl,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]
/-- Consecutive noisy Clifford channel pushing identities. -/
theorem consecutive_clifford_channel_push {n : ℕ} (U₀ U₁ : cliffordGroup n)
    {P₀ P₁ : PauliChannel n} (hP₀ : P₀.IsValid) (hP₁ : P₁.IsValid)
    (ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    ((KrausChannel.ofUnitary U₁.1.1).comp
      (P₁.toKrausChannel.comp ((KrausChannel.ofUnitary U₀.1.1).comp P₀.toKrausChannel))).apply ρ =
      ((KrausChannel.ofUnitary U₁.1.1).comp
        (P₁.toKrausChannel.comp
          ((P₀.cliffordConj U₀).toKrausChannel.comp (KrausChannel.ofUnitary U₀.1.1)))).apply ρ ∧
    ((KrausChannel.ofUnitary U₁.1.1).comp
      (P₁.toKrausChannel.comp ((KrausChannel.ofUnitary U₀.1.1).comp P₀.toKrausChannel))).apply ρ =
      ((KrausChannel.ofUnitary (U₁ * U₀).1.1).comp
        (((P₁.cliffordConj U₀⁻¹).toKrausChannel).comp P₀.toKrausChannel)).apply ρ := by
  refine ⟨?_, consecutive_clifford_channel_push_all_unitaries U₀ U₁ hP₁ ρ⟩
  simp only [KrausChannel.apply_comp]
  rw [← KrausChannel.apply_comp (KrausChannel.ofUnitary U₀.1.1) P₀.toKrausChannel ρ,
    P₀.toKrausChannel_cliffordConj_apply U₀ hP₀ ρ, KrausChannel.apply_comp]
/-- Clifford conjugation preserves `errorProb` of any valid `n`-qubit Pauli channel. -/
theorem errorProb_cliffordConj {n : ℕ} (U : cliffordGroup n) {P : PauliChannel n}
    (hP : P.IsValid) :
    errorProb (P.cliffordConj U).toKrausChannel = errorProb P.toKrausChannel := by
  rw [errorProb_def, errorProb_def, avgGateFidelity_one_eq_trace_superoperator
      ((P.cliffordConj U).toKrausChannel_isValid (P.isValid_cliffordConj U hP)),
    avgGateFidelity_one_eq_trace_superoperator (P.toKrausChannel_isValid hP),
    trace_superoperator_pauliChannel_re (P.isValid_cliffordConj U hP),
    trace_superoperator_pauliChannel_re hP, P.prob_cliffordConj_zero U]
/-- Left-to-right product of ideal Clifford unitaries in `(U_i, P_i)` pairs. -/
noncomputable def composeCliffordUnitaries (n : ℕ) :
    List (cliffordGroup n × PauliChannel n) → cliffordGroup n
  | [] => 1 | (U, _) :: rest => composeCliffordUnitaries n rest * U
@[simp] theorem composeCliffordUnitaries_nil (n : ℕ) : composeCliffordUnitaries n [] = 1 := by rfl
@[simp] theorem composeCliffordUnitaries_cons (n : ℕ) (U : cliffordGroup n) (P : PauliChannel n)
    (rest : List (cliffordGroup n × PauliChannel n)) :
    composeCliffordUnitaries n ((U, P) :: rest) = composeCliffordUnitaries n rest * U := by rfl
/-- Left-to-right horizontal composition of `n`-qubit Pauli channels. -/
noncomputable def composePauliChannels (n : ℕ) :
    List (PauliChannel n) → KrausChannel (Fin n → ZMod 2)
  | [] => KrausChannel.id (Fin n → ZMod 2)
  | Q :: rest => (composePauliChannels n rest).comp Q.toKrausChannel
@[simp] theorem composePauliChannels_nil (n : ℕ) :
    composePauliChannels n [] = KrausChannel.id (Fin n → ZMod 2) := by rfl
@[simp] theorem composePauliChannels_cons (n : ℕ) (Q : PauliChannel n)
    (rest : List (PauliChannel n)) : composePauliChannels n (Q :: rest) =
      (composePauliChannels n rest).comp Q.toKrausChannel := by rfl
/-- Left-to-right horizontal composition of noisy Clifford gates `(U_i, P_i)`. -/
noncomputable def composeNoisyCliffordGates (n : ℕ) :
    List (cliffordGroup n × PauliChannel n) → KrausChannel (Fin n → ZMod 2)
  | [] => KrausChannel.id (Fin n → ZMod 2)
  | (U, P) :: rest => (composeNoisyCliffordGates n rest).comp
      ((KrausChannel.ofUnitary U.1.1).comp P.toKrausChannel)
@[simp] theorem composeNoisyCliffordGates_nil (n : ℕ) :
    composeNoisyCliffordGates n [] = KrausChannel.id (Fin n → ZMod 2) := by rfl
@[simp] theorem composeNoisyCliffordGates_cons (n : ℕ) (U : cliffordGroup n) (P : PauliChannel n)
    (rest : List (cliffordGroup n × PauliChannel n)) :
    composeNoisyCliffordGates n ((U, P) :: rest) = (composeNoisyCliffordGates n rest).comp
      ((KrausChannel.ofUnitary U.1.1).comp P.toKrausChannel) := by rfl
/-- Conjugated Pauli channels obtained by pushing all ideal Clifford unitaries to the end. -/
noncomputable def pushedPauliChannels (n : ℕ) :
    List (cliffordGroup n × PauliChannel n) → List (PauliChannel n)
  | [] => []
  | (U, P) :: rest => P :: (pushedPauliChannels n rest).map fun Q ↦ Q.cliffordConj U⁻¹
@[simp] theorem pushedPauliChannels_nil (n : ℕ) : pushedPauliChannels n [] = [] := by rfl
@[simp] theorem pushedPauliChannels_cons (n : ℕ) (U : cliffordGroup n) (P : PauliChannel n)
    (rest : List (cliffordGroup n × PauliChannel n)) : pushedPauliChannels n ((U, P) :: rest) =
      P :: (pushedPauliChannels n rest).map fun Q ↦ Q.cliffordConj U⁻¹ := by rfl
private lemma composePauliChannels_push_unitary {n : ℕ} (U : cliffordGroup n)
    (Qs : List (PauliChannel n)) (hQs : ∀ Q ∈ Qs, Q.IsValid)
    (ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    ((composePauliChannels n Qs).comp (KrausChannel.ofUnitary U.1.1)).apply ρ =
      ((KrausChannel.ofUnitary U.1.1).comp
        (composePauliChannels n (Qs.map fun Q ↦ Q.cliffordConj U⁻¹))).apply ρ := by
  induction Qs generalizing ρ with
  | nil => simp [KrausChannel.apply_comp]
  | cons Q rest ih =>
    simp only [List.map_cons, composePauliChannels_cons, KrausChannel.apply_comp]
    rw [← KrausChannel.apply_comp Q.toKrausChannel (KrausChannel.ofUnitary U.1.1) ρ,
      clifford_push_unitary_right U (hQs Q List.mem_cons_self) ρ, KrausChannel.apply_comp,
      ← KrausChannel.apply_comp (composePauliChannels n rest) (KrausChannel.ofUnitary U.1.1),
      ih fun R hR ↦ hQs R (List.mem_cons_of_mem Q hR), KrausChannel.apply_comp]
/-- Inductive Clifford channel pushing for `m` horizontal noisy Clifford gates. -/
theorem composeNoisyCliffordGates_push (n : ℕ)
    (gates : List (cliffordGroup n × PauliChannel n)) (hgates : ∀ g ∈ gates, g.2.IsValid) :
    let Qs := pushedPauliChannels n gates
    Qs.length = gates.length ∧ (∀ Q ∈ Qs, Q.IsValid) ∧
      (Qs.map fun Q ↦ errorProb Q.toKrausChannel) =
        (gates.map fun g ↦ errorProb g.2.toKrausChannel) ∧
      ∀ ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ,
        (composeNoisyCliffordGates n gates).apply ρ =
          ((KrausChannel.ofUnitary (composeCliffordUnitaries n gates).1.1).comp
            (composePauliChannels n Qs)).apply ρ := by
  induction gates with
  | nil => simp [KrausChannel.apply_comp]
  | cons g rest ih =>
    rcases g with ⟨U, P⟩; have hP : P.IsValid := hgates (U, P) List.mem_cons_self
    obtain ⟨hlen, hvalid, herr, happl⟩ := ih fun x hx ↦ hgates x (List.mem_cons_of_mem _ hx)
    refine ⟨by simp [hlen], fun Q hQ ↦ ?_, ?_, fun ρ ↦ ?_⟩
    · simp only [pushedPauliChannels_cons, List.mem_cons, List.mem_map] at hQ
      rcases hQ with rfl | ⟨R, hR, rfl⟩; exacts [hP, R.isValid_cliffordConj U⁻¹ (hvalid R hR)]
    · simp only [pushedPauliChannels_cons, List.map_cons]; congr 1; rw [List.map_map]
      exact (List.map_congr_left fun Q hQ ↦ errorProb_cliffordConj U⁻¹ (hvalid Q hQ)).trans herr
    · simp only [composeNoisyCliffordGates_cons, composeCliffordUnitaries_cons,
        pushedPauliChannels_cons, composePauliChannels_cons, KrausChannel.apply_comp]
      rw [happl, KrausChannel.apply_comp,
        ← KrausChannel.apply_comp (composePauliChannels n (pushedPauliChannels n rest))
          (KrausChannel.ofUnitary U.1.1),
        composePauliChannels_push_unitary U (pushedPauliChannels n rest) hvalid,
        KrausChannel.apply_comp]
      simp only [KrausChannel.apply_ofUnitary, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        show (composeCliffordUnitaries n rest * U).1.1 =
          (composeCliffordUnitaries n rest).1.1 * U.1.1 from rfl]
/-- Existential formulation of `composeNoisyCliffordGates_push`. -/
theorem exists_pauliChannels_composeNoisyCliffordGates (n : ℕ)
    (gates : List (cliffordGroup n × PauliChannel n)) (hgates : ∀ g ∈ gates, g.2.IsValid) :
    ∃ Qs : List (PauliChannel n),
      Qs.length = gates.length ∧ (∀ Q ∈ Qs, Q.IsValid) ∧
        (Qs.map fun Q ↦ errorProb Q.toKrausChannel) =
          (gates.map fun g ↦ errorProb g.2.toKrausChannel) ∧
        ∀ ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ,
          (composeNoisyCliffordGates n gates).apply ρ =
            ((KrausChannel.ofUnitary (composeCliffordUnitaries n gates).1.1).comp
              (composePauliChannels n Qs)).apply ρ :=
  ⟨pushedPauliChannels n gates, composeNoisyCliffordGates_push n gates hgates⟩
/-- Average gate fidelity of `E₁.comp E₀` in terms of `Re Tr[S_{E₁} S_{E₀}]`. -/
theorem avgGateFidelity_comp_eq_trace_mul {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {E₀ E₁ : KrausChannel d} (hE₀ : E₀.IsValid) (hE₁ : E₁.IsValid) :
    avgGateFidelity 1 (E₁.comp E₀) = (superoperator E₁ * superoperator E₀).trace.re /
      ((Fintype.card d : ℝ) * ((Fintype.card d : ℝ) + 1)) + 1 / ((Fintype.card d : ℝ) + 1) := by
  rw [avgGateFidelity_one_eq_trace_superoperator (KrausChannel.isValid_comp hE₁ hE₀),
    superoperator_comp]
/-- Average gate fidelity of two consecutive noisy Clifford gates relative to `U₁ * U₀`. -/
theorem avgGateFidelity_consecutive_clifford {n : ℕ} (U₀ U₁ : cliffordGroup n)
    {P₀ P₁ : PauliChannel n} (hP₀ : P₀.IsValid) (hP₁ : P₁.IsValid) :
    let Ec := (KrausChannel.ofUnitary U₁.1.1).comp
      (P₁.toKrausChannel.comp ((KrausChannel.ofUnitary U₀.1.1).comp P₀.toKrausChannel))
    let P₁' := P₁.cliffordConj U₀⁻¹
    avgGateFidelity (U₁ * U₀).1.1 Ec =
      avgGateFidelity 1 (P₁'.toKrausChannel.comp P₀.toKrausChannel) ∧
      avgGateFidelity (U₁ * U₀).1.1 Ec =
        (superoperator P₁'.toKrausChannel * superoperator P₀.toKrausChannel).trace.re /
          ((2 ^ n : ℝ) * ((2 ^ n : ℝ) + 1)) + 1 / ((2 ^ n : ℝ) + 1) := by
  intro Ec P₁'
  have heq : avgGateFidelity (U₁ * U₀).1.1 Ec =
      avgGateFidelity 1 (P₁'.toKrausChannel.comp P₀.toKrausChannel) := by
    rw [avgGateFidelity_congr (U₁ * U₀).1.1
      (consecutive_clifford_channel_push_all_unitaries U₀ U₁ hP₁),
      avgGateFidelity_ofUnitary_comp (U₁ * U₀).1.2]
  exact ⟨heq, heq.trans (by rw [avgGateFidelity_comp_eq_trace_mul (P₀.toKrausChannel_isValid hP₀)
    (P₁'.toKrausChannel_isValid (P₁.isValid_cliffordConj U₀⁻¹ hP₁)), card_qubitSpace])⟩
/-- Superoperator product trace identity:
`Tr[S_{E₁} S_{E₀}] = Tr[S_{E₀}] + Tr[S_{E₁}] - t^2 + Tr[(1 - S_{E₁})(1 - S_{E₀})]`. -/
theorem trace_superoperator_mul_eq {d : Type*} [Fintype d] [DecidableEq d]
    (E₀ E₁ : KrausChannel d) :
    (superoperator E₁ * superoperator E₀).trace =
      (superoperator E₀).trace + (superoperator E₁).trace - ((Fintype.card d : ℕ) ^ 2 : ℂ) +
        ((1 - superoperator E₁) * (1 - superoperator E₀)).trace := by
  have hexp : (1 - superoperator E₁) * (1 - superoperator E₀) =
      1 - superoperator E₁ - superoperator E₀ + superoperator E₁ * superoperator E₀ := by
    simp only [mul_sub, sub_mul, mul_one, one_mul]; abel
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one,
    Fintype.card_prod, Nat.cast_mul, ← sq]; ring
/-- Real-part form of `trace_superoperator_mul_eq`. -/
theorem trace_superoperator_mul_re_eq {d : Type*} [Fintype d] [DecidableEq d]
    (E₀ E₁ : KrausChannel d) :
    (superoperator E₁ * superoperator E₀).trace.re =
      (superoperator E₀).trace.re + (superoperator E₁).trace.re - (Fintype.card d : ℝ) ^ 2 +
        ((1 - superoperator E₁) * (1 - superoperator E₀)).trace.re := by
  simpa [sq] using congrArg Complex.re (trace_superoperator_mul_eq E₀ E₁)
end ConsecutiveErrorChannel

/-! ### 4. Superoperator Trace Bounds and Consecutive Fidelity Approximation -/
section SuperoperatorBoundsAndApprox
private lemma trace_superoperator_pauliBasis_mul (n : ℕ) (i j : Fin n → Fin 4) :
    (superoperator (KrausChannel.ofUnitary (pauliBasis n i)) *
      superoperator (KrausChannel.ofUnitary (pauliBasis n j))).trace =
      if i = j then ((2 ^ n : ℕ) ^ 2 : ℂ) else 0 := by
  have hcomp : (KrausChannel.ofUnitary (pauliBasis n i)).comp
      (KrausChannel.ofUnitary (pauliBasis n j)) =
      KrausChannel.ofUnitary (pauliBasis n i * pauliBasis n j) := by
    ext : 1; simp [KrausChannel.kraus_comp, KrausChannel.kraus_ofUnitary]
  have hmap : ((pauliBasis n i * pauliBasis n j).map star).trace =
      star (pauliBasis n i * pauliBasis n j).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, star_sum]
  rw [← superoperator_comp, hcomp, superoperator_ofUnitary, Matrix.trace_kronecker,
    hmap, trace_pauliBasis_mul]; split_ifs <;> simp [sq]
/-- Identity-component probability relation `1 - P.prob 0 = ((2^n + 1) / 2^n) * errorProb P`. -/
theorem pauliChannel_one_sub_prob_zero {n : ℕ} {P : PauliChannel n} (hP : P.IsValid) :
    1 - P.prob 0 = ((2 ^ n : ℝ) + 1) / (2 ^ n : ℝ) * errorProb P.toKrausChannel := by
  have ht : ((2 ^ n : ℝ)) ^ 2 ≠ 0 := by positivity
  have h1 := trace_superoperator_div_card_sq (P.toKrausChannel_isValid hP)
  rw [card_qubitSpace, trace_superoperator_pauliChannel_re hP] at h1
  push_cast at h1; rw [mul_comm, mul_div_cancel_right₀ _ ht] at h1; linarith
/-- Total non-identity error weight `∑_{k ≠ 0} P.prob k = ((2^n + 1) / 2^n) * errorProb P`. -/
theorem pauliChannel_sum_erase_zero {n : ℕ} {P : PauliChannel n} (hP : P.IsValid) :
    ∑ k ∈ (Finset.univ : Finset (Fin n → Fin 4)).erase 0, P.prob k =
      ((2 ^ n : ℝ) + 1) / (2 ^ n : ℝ) * errorProb P.toKrausChannel := by
  have hsum := (Finset.add_sum_erase Finset.univ P.prob (Finset.mem_univ 0)).trans
    ((PauliChannel.isValid_iff P).mp hP).2
  linarith [pauliChannel_one_sub_prob_zero hP]
/-- Maximal physical error probability of a valid `n`-qubit Pauli channel. -/
theorem errorProb_pauliChannel_le {n : ℕ} {P : PauliChannel n} (hP : P.IsValid) :
    errorProb P.toKrausChannel ≤ (2 ^ n : ℝ) / ((2 ^ n : ℝ) + 1) := by
  have h0 := P.prob_nonneg hP 0; have hrel := pauliChannel_one_sub_prob_zero hP
  have ht : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  rw [div_mul_eq_mul_div] at hrel
  have hle : ((2 ^ n : ℝ) + 1) * errorProb P.toKrausChannel / (2 ^ n : ℝ) ≤ 1 := by linarith
  rw [div_le_one ht] at hle; rw [le_div_iff₀ (by positivity)]; linarith
/-- Exact superoperator deviation trace formula for valid `n`-qubit Pauli channels. -/
theorem trace_one_sub_superoperator_mul_pauliChannel {n : ℕ}
    {P₀ P₁ : PauliChannel n} (hP₀ : P₀.IsValid) (hP₁ : P₁.IsValid) :
    ((1 - superoperator P₁.toKrausChannel) * (1 - superoperator P₀.toKrausChannel)).trace.re =
      ((2 ^ n : ℝ) + 1) ^ 2 * errorProb P₀.toKrausChannel * errorProb P₁.toKrausChannel +
        ((2 ^ n : ℝ)) ^ 2 *
          ∑ k ∈ (Finset.univ : Finset (Fin n → Fin 4)).erase 0, P₁.prob k * P₀.prob k := by
  let S : Finset (Fin n → Fin 4) := (Finset.univ : Finset (Fin n → Fin 4)).erase 0
  let B := fun k : Fin n → Fin 4 ↦ superoperator (KrausChannel.ofUnitary (pauliBasis n k))
  have hB0 : B 0 = 1 := by
    have h1 : (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ).map star = 1 := by
      ext i j; simp [Matrix.one_apply]
    dsimp only [B]; rw [pauliBasis_zero, superoperator_ofUnitary, h1, Matrix.one_kronecker_one]
  have hdecomp : ∀ {P : PauliChannel n} (hP : P.IsValid),
      1 - superoperator P.toKrausChannel =
        ((1 - P.prob 0 : ℝ) : ℂ) • 1 - ∑ k ∈ S, (P.prob k : ℂ) • B k := fun {P} hP ↦ by
    rw [superoperator_pauliChannel hP, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    change 1 - ((P.prob 0 : ℂ) • B 0 + ∑ k ∈ S, (P.prob k : ℂ) • B k) = _
    rw [hB0]; push_cast; rw [sub_smul, one_smul, sub_add_eq_sub_sub]
  have hcard : (1 : Matrix ((Fin n → ZMod 2) × (Fin n → ZMod 2)) _ ℂ).trace =
      ((2 ^ n : ℕ) ^ 2 : ℂ) := by
    rw [Matrix.trace_one, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Nat.cast_mul, sq]
  have htr_sub : ∀ P : PauliChannel n, (∑ k ∈ S, (P.prob k : ℂ) • B k).trace = 0 := fun P ↦ by
    rw [Matrix.trace_sum]; exact Finset.sum_eq_zero fun k hk ↦ by
      rw [Matrix.trace_smul, trace_superoperator_pauliBasis_ne_zero n (Finset.ne_of_mem_erase hk),
        smul_zero]
  have htr_prod :
      ((∑ i ∈ S, (P₁.prob i : ℂ) • B i) * (∑ j ∈ S, (P₀.prob j : ℂ) • B j)).trace =
        ((2 ^ n : ℕ) ^ 2 : ℂ) * ∑ k ∈ S, (P₁.prob k : ℂ) * (P₀.prob k : ℂ) := by
    rw [Finset.sum_mul, Matrix.trace_sum]
    simp_rw [Finset.mul_sum, Matrix.trace_sum, smul_mul_smul_comm, Matrix.trace_smul]
    dsimp only [B]; simp_rw [trace_superoperator_pauliBasis_mul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) fun hi' ↦ (hi' hi).elim]
    simp only [↓reduceIte]; ring
  have hcomplex :
      ((1 - superoperator P₁.toKrausChannel) * (1 - superoperator P₀.toKrausChannel)).trace =
        ((((1 - P₁.prob 0) * (1 - P₀.prob 0) +
          ∑ k ∈ S, P₁.prob k * P₀.prob k) * ((2 ^ n : ℝ)) ^ 2 : ℝ) : ℂ) := by
    rw [hdecomp hP₁, hdecomp hP₀, sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, mul_one,
      smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    simp only [Matrix.trace_sub, Matrix.trace_smul, hcard, htr_sub, htr_prod, smul_eq_mul]
    push_cast; ring
  have hre := (congrArg Complex.re hcomplex).trans (Complex.ofReal_re _)
  rw [hre, pauliChannel_one_sub_prob_zero hP₁, pauliChannel_one_sub_prob_zero hP₀]
  have ht : (2 ^ n : ℝ) ≠ 0 := by positivity
  field_simp [ht]; ring
private lemma pauliChannel_isValid_and_errorProb {n : ℕ} {P : PauliChannel n} {p : ℝ}
    (hnn : ∀ k, 0 ≤ P.prob k) (h0 : P.prob 0 = 1 - ((2 ^ n : ℝ) + 1) / (2 ^ n : ℝ) * p)
    (hsum : ∑ k ∈ (Finset.univ : Finset (Fin n → Fin 4)).erase 0, P.prob k =
      ((2 ^ n : ℝ) + 1) / (2 ^ n : ℝ) * p) : P.IsValid ∧ errorProb P.toKrausChannel = p := by
  have hvalid : P.IsValid := (PauliChannel.isValid_iff P).mpr
    ⟨hnn, by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), h0, hsum]; ring⟩
  have hrel := pauliChannel_one_sub_prob_zero hvalid; rw [h0] at hrel
  exact ⟨hvalid, mul_left_cancel₀ (by positivity : ((2 ^ n : ℝ) + 1) / (2 ^ n : ℝ) ≠ 0)
    (by linarith)⟩
private lemma pauli_mul_p_le_one {n : ℕ} {p : ℝ}
    (hp1 : p ≤ (2 ^ n : ℝ) / ((2 ^ n : ℝ) + 1)) :
    ((2 ^ n : ℝ) + 1) / (2 ^ n : ℝ) * p ≤ 1 := by
  have ht : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_mul_eq_mul_div, div_le_one ht, mul_comm]; exact (le_div_iff₀ (by positivity)).mp hp1
/-- Symmetric `n`-qubit Pauli channel with uniform weight across all `4^n - 1` Paulis ≠ `I`. -/
noncomputable def uniformPauliChannel (n : ℕ) (p : ℝ) : PauliChannel n where
  prob k := if k = 0 then 1 - ((2 ^ n : ℝ) + 1) / (2 ^ n : ℝ) * p
    else ((2 ^ n : ℝ) + 1) * p / ((2 ^ n : ℝ) * (((2 ^ n : ℝ)) ^ 2 - 1))
@[simp] theorem prob_uniformPauliChannel (n : ℕ) (p : ℝ) (k : Fin n → Fin 4) :
    (uniformPauliChannel n p).prob k =
      if k = 0 then 1 - ((2 ^ n : ℝ) + 1) / (2 ^ n : ℝ) * p
      else ((2 ^ n : ℝ) + 1) * p / ((2 ^ n : ℝ) * (((2 ^ n : ℝ)) ^ 2 - 1)) := by rfl
private lemma card_erase_zero_pauliIdx (n : ℕ) :
    (((Finset.univ : Finset (Fin n → Fin 4)).erase 0).card : ℝ) = ((2 ^ n : ℝ)) ^ 2 - 1 := by
  have hcard : (Fintype.card (Fin n → Fin 4) : ℝ) = ((2 ^ n : ℝ)) ^ 2 := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
    Nat.cast_sub Fintype.card_pos, hcard, Nat.cast_one]
private lemma two_pow_sq_sub_one_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < ((2 ^ n : ℝ)) ^ 2 - 1 := by
  have : (2 : ℝ) ≤ 2 ^ n :=
    (show (2 : ℝ) = 2 ^ 1 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) hn)
  nlinarith
/-- Validity and exact error probability of `uniformPauliChannel n p`. -/
theorem isValid_and_errorProb_uniformPauliChannel {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ (2 ^ n : ℝ) / ((2 ^ n : ℝ) + 1)) :
    (uniformPauliChannel n p).IsValid ∧
      errorProb (uniformPauliChannel n p).toKrausChannel = p := by
  let t : ℝ := 2 ^ n; have ht_pos : 0 < t := by positivity
  have ht2_pos : 0 < t ^ 2 - 1 := two_pow_sq_sub_one_pos hn
  have hle := pauli_mul_p_le_one hp1
  refine pauliChannel_isValid_and_errorProb (fun k ↦ ?_) (by simp) ?_
  · rw [prob_uniformPauliChannel]; split_ifs
    · change 0 ≤ 1 - (t + 1) / t * p; linarith
    · change 0 ≤ (t + 1) * p / (t * (t ^ 2 - 1)); positivity
  · rw [Finset.sum_congr rfl fun k hk ↦ by
        simp only [prob_uniformPauliChannel, Finset.ne_of_mem_erase hk, ↓reduceIte]; rfl,
      Finset.sum_const, nsmul_eq_mul, card_erase_zero_pauliIdx n]
    change (t ^ 2 - 1) * ((t + 1) * p / (t * (t ^ 2 - 1))) = (t + 1) / t * p
    field_simp [ht_pos.ne', ht2_pos.ne']
/-- Interior extremum `f_{ex} = (t + 1)^2 / ((t^2 - 1) t^2) * p₀ * p₁` for `1 ≤ n`. -/
theorem uniform_pauli_overlap_eq {n : ℕ} (hn : 1 ≤ n) (p₀ p₁ : ℝ) :
    ∑ k ∈ (Finset.univ : Finset (Fin n → Fin 4)).erase 0,
      (uniformPauliChannel n p₁).prob k * (uniformPauliChannel n p₀).prob k =
      ((2 ^ n : ℝ) + 1) ^ 2 / ((((2 ^ n : ℝ)) ^ 2 - 1) * ((2 ^ n : ℝ)) ^ 2) * p₀ * p₁ := by
  let t : ℝ := 2 ^ n; have ht_pos : 0 < t := by positivity
  have ht2_pos : 0 < t ^ 2 - 1 := two_pow_sq_sub_one_pos hn
  rw [Finset.sum_congr rfl fun k hk ↦ by
      simp only [prob_uniformPauliChannel, Finset.ne_of_mem_erase hk, ↓reduceIte]; rfl,
    Finset.sum_const, nsmul_eq_mul, card_erase_zero_pauliIdx n]
  change (t ^ 2 - 1) * (((t + 1) * p₁ / (t * (t ^ 2 - 1))) *
      ((t + 1) * p₀ / (t * (t ^ 2 - 1)))) = (t + 1) ^ 2 / ((t ^ 2 - 1) * t ^ 2) * p₀ * p₁
  field_simp [ht_pos.ne', ht2_pos.ne']
/-- Global minimum and maximum bounds on the non-identity Pauli probability overlap sum. -/
theorem pauli_overlap_bounds {n : ℕ} {P₀ P₁ : PauliChannel n}
    (hP₀ : P₀.IsValid) (hP₁ : P₁.IsValid) :
    let S := (Finset.univ : Finset (Fin n → Fin 4)).erase 0
    0 ≤ ∑ k ∈ S, P₁.prob k * P₀.prob k ∧
      ∑ k ∈ S, P₁.prob k * P₀.prob k ≤ (∑ k ∈ S, P₁.prob k) * (∑ k ∈ S, P₀.prob k) ∧
      (∑ k ∈ S, P₁.prob k) * (∑ k ∈ S, P₀.prob k) =
        ((2 ^ n : ℝ) + 1) ^ 2 / ((2 ^ n : ℝ)) ^ 2 *
          errorProb P₀.toKrausChannel * errorProb P₁.toKrausChannel := by
  let S := (Finset.univ : Finset (Fin n → Fin 4)).erase 0
  refine ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (P₁.prob_nonneg hP₁ k) (P₀.prob_nonneg hP₀ k),
    (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ P₀.prob_nonneg hP₀ j) hk)
      (P₁.prob_nonneg hP₁ k)).trans_eq (Finset.sum_mul S P₁.prob (∑ j ∈ S, P₀.prob j)).symm, ?_⟩
  rw [pauliChannel_sum_erase_zero hP₁, pauliChannel_sum_erase_zero hP₀]
  have ht : (2 ^ n : ℝ) ≠ 0 := by positivity
  field_simp [ht]
/-- Two-sided superoperator product trace bounds (`\label{lem:bound}` / `T1`). -/
theorem trace_one_sub_superoperator_mul_bounds {n : ℕ}
    {P₀ P₁ : PauliChannel n} (hP₀ : P₀.IsValid) (hP₁ : P₁.IsValid) :
    let t : ℝ := 2 ^ n; let p₀ := errorProb P₀.toKrausChannel
    let p₁ := errorProb P₁.toKrausChannel
    let A₀ := 1 - superoperator P₀.toKrausChannel; let A₁ := 1 - superoperator P₁.toKrausChannel
    (t + 1) ^ 2 * p₀ * p₁ ≤ (A₁ * A₀).trace.re ∧
      (A₁ * A₀).trace.re ≤ 2 * (t + 1) ^ 2 * p₀ * p₁ := by
  intro t p₀ p₁ A₀ A₁; have htr := trace_one_sub_superoperator_mul_pauliChannel hP₀ hP₁
  obtain ⟨hlow, hmid, hprod⟩ := pauli_overlap_bounds hP₀ hP₁
  have ht_pos : (0 : ℝ) < t := by positivity
  have ht2_pos : (0 : ℝ) < t ^ 2 := by positivity
  have h0 : 0 ≤ t ^ 2 * ∑ k ∈ (Finset.univ : Finset (Fin n → Fin 4)).erase 0,
      P₁.prob k * P₀.prob k := mul_nonneg ht2_pos.le hlow
  have h1 : t ^ 2 * (∑ k ∈ (Finset.univ : Finset (Fin n → Fin 4)).erase 0,
      P₁.prob k * P₀.prob k) ≤ (t + 1) ^ 2 * p₀ * p₁ :=
    (mul_le_mul_of_nonneg_left (hmid.trans_eq hprod) ht2_pos.le).trans_eq
      (by change t ^ 2 * ((t + 1) ^ 2 / t ^ 2 * p₀ * p₁) = _; field_simp [ht_pos.ne'])
  exact ⟨by linarith, by linarith⟩
/-- Single-Pauli error channel concentrating all non-identity weight onto `k₀`. -/
noncomputable def singlePauliChannel (n : ℕ) (k₀ : Fin n → Fin 4) (p : ℝ) : PauliChannel n where
  prob k := if k = 0 then 1 - ((2 ^ n : ℝ) + 1) / (2 ^ n : ℝ) * p
    else if k = k₀ then ((2 ^ n : ℝ) + 1) / (2 ^ n : ℝ) * p else 0
@[simp] theorem prob_singlePauliChannel (n : ℕ) (k₀ : Fin n → Fin 4) (p : ℝ)
    (k : Fin n → Fin 4) :
    (singlePauliChannel n k₀ p).prob k =
      if k = 0 then 1 - ((2 ^ n : ℝ) + 1) / (2 ^ n : ℝ) * p
      else if k = k₀ then ((2 ^ n : ℝ) + 1) / (2 ^ n : ℝ) * p else 0 := by rfl
/-- Validity and exact error probability of `singlePauliChannel n k₀ p` for `k₀ ≠ 0`. -/
theorem isValid_and_errorProb_singlePauliChannel {n : ℕ} {k₀ : Fin n → Fin 4} (hk₀ : k₀ ≠ 0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ (2 ^ n : ℝ) / ((2 ^ n : ℝ) + 1)) :
    (singlePauliChannel n k₀ p).IsValid ∧
      errorProb (singlePauliChannel n k₀ p).toKrausChannel = p := by
  have hmul_le := pauli_mul_p_le_one hp1
  refine pauliChannel_isValid_and_errorProb (fun k ↦ ?_) (by simp) ?_
  · rw [prob_singlePauliChannel]; split_ifs <;> first | linarith | positivity
  · rw [Finset.sum_eq_single k₀ (fun k hk hkk₀ ↦ by simp [Finset.ne_of_mem_erase hk, hkk₀])
      (fun hm ↦ (hm (Finset.mem_erase.mpr ⟨hk₀, Finset.mem_univ k₀⟩)).elim)]; simp [hk₀]
/-- Sharpness of the lower bound in `trace_one_sub_superoperator_mul_bounds` (`X_0` vs `Z_0`). -/
theorem trace_one_sub_superoperator_mul_lower_sharp {n : ℕ} (hn : 1 ≤ n)
    {p₀ p₁ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ (2 ^ n : ℝ) / ((2 ^ n : ℝ) + 1))
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ (2 ^ n : ℝ) / ((2 ^ n : ℝ) + 1)) :
    ∃ P₀ P₁ : PauliChannel n, P₀.IsValid ∧ P₁.IsValid ∧
      errorProb P₀.toKrausChannel = p₀ ∧ errorProb P₁.toKrausChannel = p₁ ∧
      ((1 - superoperator P₁.toKrausChannel) *
        (1 - superoperator P₀.toKrausChannel)).trace.re = ((2 ^ n : ℝ) + 1) ^ 2 * p₀ * p₁ := by
  let q₀ : Fin n := ⟨0, hn⟩; let kX : Fin n → Fin 4 := Pi.single q₀ 1
  let kZ : Fin n → Fin 4 := Pi.single q₀ 3
  have hkX : kX ≠ 0 := fun h ↦ by simpa [kX] using congrFun h q₀
  have hkZ : kZ ≠ 0 := fun h ↦ by simpa [kZ] using congrFun h q₀
  have hkXZ : kZ ≠ kX := fun h ↦ by have hq := congrFun h q₀; simp [kX, kZ] at hq
  obtain ⟨hP₀, herr₀⟩ := isValid_and_errorProb_singlePauliChannel hkX hp₀0 hp₀1
  obtain ⟨hP₁, herr₁⟩ := isValid_and_errorProb_singlePauliChannel hkZ hp₁0 hp₁1
  refine ⟨singlePauliChannel n kX p₀, singlePauliChannel n kZ p₁, hP₀, hP₁, herr₀, herr₁, ?_⟩
  rw [trace_one_sub_superoperator_mul_pauliChannel hP₀ hP₁, herr₀, herr₁, Finset.sum_eq_zero
    fun k hk ↦ by by_cases h : k = kZ <;> simp_all [Finset.ne_of_mem_erase hk],
    mul_zero, add_zero]
/-- Sharpness of the upper bound in `trace_one_sub_superoperator_mul_bounds` (`X_0` vs `X_0`). -/
theorem trace_one_sub_superoperator_mul_upper_sharp {n : ℕ} (hn : 1 ≤ n)
    {p₀ p₁ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ (2 ^ n : ℝ) / ((2 ^ n : ℝ) + 1))
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ (2 ^ n : ℝ) / ((2 ^ n : ℝ) + 1)) :
    ∃ P₀ P₁ : PauliChannel n, P₀.IsValid ∧ P₁.IsValid ∧
      errorProb P₀.toKrausChannel = p₀ ∧ errorProb P₁.toKrausChannel = p₁ ∧
      ((1 - superoperator P₁.toKrausChannel) *
        (1 - superoperator P₀.toKrausChannel)).trace.re =
        2 * ((2 ^ n : ℝ) + 1) ^ 2 * p₀ * p₁ := by
  let q₀ : Fin n := ⟨0, hn⟩; let kX : Fin n → Fin 4 := Pi.single q₀ 1
  have hkX : kX ≠ 0 := fun h ↦ by simpa [kX] using congrFun h q₀
  obtain ⟨hP₀, herr₀⟩ := isValid_and_errorProb_singlePauliChannel hkX hp₀0 hp₀1
  obtain ⟨hP₁, herr₁⟩ := isValid_and_errorProb_singlePauliChannel hkX hp₁0 hp₁1
  refine ⟨singlePauliChannel n kX p₀, singlePauliChannel n kX p₁, hP₀, hP₁, herr₀, herr₁, ?_⟩
  rw [trace_one_sub_superoperator_mul_pauliChannel hP₀ hP₁, herr₀, herr₁, Finset.sum_eq_single kX
    (fun k hk hkkX ↦ by simp [prob_singlePauliChannel, Finset.ne_of_mem_erase hk, hkkX])
    (fun hm ↦ (hm (Finset.mem_erase.mpr ⟨hkX, Finset.mem_univ kX⟩)).elim)]
  simp only [prob_singlePauliChannel, hkX, ↓reduceIte]
  have ht : (2 ^ n : ℝ) ≠ 0 := by positivity
  field_simp [ht]; ring
/-- Exact sequential average gate fidelity identity. -/
theorem avgGateFidelity_comp_eq_one_sub_add_trace {d : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d]
    {E₀ E₁ : KrausChannel d} (hE₀ : E₀.IsValid) (hE₁ : E₁.IsValid) :
    avgGateFidelity 1 (E₁.comp E₀) =
      1 - errorProb E₀ - errorProb E₁ +
        ((1 - superoperator E₁) * (1 - superoperator E₀)).trace.re /
          ((Fintype.card d : ℝ) * ((Fintype.card d : ℝ) + 1)) := by
  rw [avgGateFidelity_comp_eq_trace_mul hE₀ hE₁, trace_superoperator_mul_re_eq,
    trace_superoperator_re_eq hE₀, trace_superoperator_re_eq hE₁]
  have hd : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd1 : (Fintype.card d : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hd, hd1]; ring
/-- Tight consecutive Pauli-channel fidelity approximation bounds valid for all `n : ℕ`. -/
theorem avgGateFidelity_comp_pauliChannel_tight_bounds {n : ℕ}
    {P₀ P₁ : PauliChannel n} (hP₀ : P₀.IsValid) (hP₁ : P₁.IsValid) :
    let p₀ := errorProb P₀.toKrausChannel; let p₁ := errorProb P₁.toKrausChannel
    p₀ * p₁ / (2 ^ n : ℝ) ≤
        avgGateFidelity 1 (P₁.toKrausChannel.comp P₀.toKrausChannel) - (1 - p₀) * (1 - p₁) ∧
      avgGateFidelity 1 (P₁.toKrausChannel.comp P₀.toKrausChannel) - (1 - p₀) * (1 - p₁) ≤
        (1 + 1 / (2 : ℝ) ^ ((n : ℤ) - 1)) * p₀ * p₁ := by
  intro p₀ p₁; let t : ℝ := 2 ^ n
  have ht_pos : 0 < t := by positivity
  have ht1_pos : 0 < t + 1 := by positivity
  have hcomp := avgGateFidelity_comp_eq_one_sub_add_trace
    (P₀.toKrausChannel_isValid hP₀) (P₁.toKrausChannel_isValid hP₁)
  rw [card_qubitSpace] at hcomp
  obtain ⟨hlow, hhigh⟩ := trace_one_sub_superoperator_mul_bounds hP₀ hP₁
  have hzpow : 1 / (2 : ℝ) ^ ((n : ℤ) - 1) = 2 / t := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_one]
    change 1 / (t / 2) = 2 / t; field_simp [ht_pos.ne']
  have hdiv₁ : p₀ * p₁ + p₀ * p₁ / t ≤
      ((1 - superoperator P₁.toKrausChannel) *
        (1 - superoperator P₀.toKrausChannel)).trace.re / (t * (t + 1)) :=
    (div_le_div_of_nonneg_right hlow (by positivity : (0 : ℝ) ≤ t * (t + 1))).trans_eq'
      (by change (t + 1) ^ 2 * p₀ * p₁ / (t * (t + 1)) = _; field_simp [ht_pos.ne', ht1_pos.ne'])
  have hdiv₂ : ((1 - superoperator P₁.toKrausChannel) *
        (1 - superoperator P₀.toKrausChannel)).trace.re / (t * (t + 1)) ≤ (2 + 2 / t) * p₀ * p₁ :=
    (div_le_div_of_nonneg_right hhigh (by positivity : (0 : ℝ) ≤ t * (t + 1))).trans_eq
      (by change 2 * (t + 1) ^ 2 * p₀ * p₁ / (t * (t + 1)) = _
          field_simp [ht_pos.ne', ht1_pos.ne'])
  rw [hcomp, hzpow]
  change p₀ * p₁ / t ≤ 1 - p₀ - p₁ + _ / (t * (t + 1)) - (1 - p₀) * (1 - p₁) ∧
    1 - p₀ - p₁ + _ / (t * (t + 1)) - (1 - p₀) * (1 - p₁) ≤ (1 + 2 / t) * p₀ * p₁
  exact ⟨by linarith, by linarith⟩
/-- Consecutive Pauli-channel fidelity approximation for all `n : ℕ` with `2^{(n : ℤ) - 1}`. -/
theorem avgGateFidelity_comp_pauliChannel_approx_zpow {n : ℕ}
    {P₀ P₁ : PauliChannel n} (hP₀ : P₀.IsValid) (hP₁ : P₁.IsValid) :
    let p₀ := errorProb P₀.toKrausChannel; let p₁ := errorProb P₁.toKrausChannel
    0 ≤ avgGateFidelity 1 (P₁.toKrausChannel.comp P₀.toKrausChannel) - (1 - p₀) * (1 - p₁) ∧
      avgGateFidelity 1 (P₁.toKrausChannel.comp P₀.toKrausChannel) - (1 - p₀) * (1 - p₁) ≤
        (1 + 1 / (2 : ℝ) ^ ((n : ℤ) - 1)) * p₀ * p₁ := by
  intro p₀ p₁; obtain ⟨hlow, hhigh⟩ := avgGateFidelity_comp_pauliChannel_tight_bounds hP₀ hP₁
  exact ⟨(div_nonneg (mul_nonneg (errorProb_nonneg (P₀.toKrausChannel_isValid hP₀))
    (errorProb_nonneg (P₁.toKrausChannel_isValid hP₁))) (by positivity)).trans hlow, hhigh⟩
/-- Consecutive Pauli-channel fidelity approximation. -/
theorem avgGateFidelity_comp_pauliChannel_approx {n : ℕ} (hn : 1 ≤ n)
    {P₀ P₁ : PauliChannel n} (hP₀ : P₀.IsValid) (hP₁ : P₁.IsValid) :
    let p₀ := errorProb P₀.toKrausChannel; let p₁ := errorProb P₁.toKrausChannel
    0 ≤ avgGateFidelity 1 (P₁.toKrausChannel.comp P₀.toKrausChannel) - (1 - p₀) * (1 - p₁) ∧
      avgGateFidelity 1 (P₁.toKrausChannel.comp P₀.toKrausChannel) - (1 - p₀) * (1 - p₁) ≤
        (1 + 1 / (2 : ℝ) ^ (n - 1)) * p₀ * p₁ := by
  obtain ⟨hlow, hhigh⟩ := avgGateFidelity_comp_pauliChannel_approx_zpow hP₀ hP₁
  have hzpow : (2 : ℝ) ^ ((n : ℤ) - 1) = (2 : ℝ) ^ (n - 1) := by
    rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  simpa [hzpow] using And.intro hlow hhigh
end SuperoperatorBoundsAndApprox

/-! ### 5. Single-Gate, Two-Gate, and Multi-Gate Noisy CNOT Cost -/
section NoisyCNOTCircuitCost
/-- Error probability of a noisy 2-qubit channel tensored with `n - 2` idle qubits (`2 ≤ n`). -/
theorem errorProb_noisyCNOT_tensor_idle {n : ℕ} (hn : 2 ≤ n)
    {E₀ : KrausChannel (Fin 2 → ZMod 2)} (hE₀ : E₀.IsValid) :
    errorProb (E₀.tensor (KrausChannel.id (Fin (n - 2) → ZMod 2))) =
      alphaFactor n * errorProb E₀ := by
  rw [errorProb_def, avgGateFidelity_tensor hE₀ (KrausChannel.isValid_id (Fin (n - 2) → ZMod 2)),
    errorProb_id, alphaFactor_def, card_qubitSpace, card_qubitSpace,
    show (2 : ℝ) ^ 2 * (2 : ℝ) ^ (n - 2) = (2 : ℝ) ^ n by rw [← pow_add, Nat.add_sub_of_le hn],
    show (2 : ℝ) ^ ((n : ℤ) - 2) = (2 : ℝ) ^ (n - 2) by
      rw [show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega, zpow_natCast]]
  have hden : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
  field_simp [hden]; ring
/-- Embedding of 2-qubit Pauli indices into `n`-qubit Pauli indices on distinct wires `c, t`. -/
def twoQubitPauliEmbed {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    (Fin 2 → Fin 4) ↪ (Fin n → Fin 4) where
  toFun r i := if i = c then r 0 else if i = t then r 1 else 0
  inj' r₁ r₂ h := by
    have h0 : r₁ 0 = r₂ 0 := by simpa using congrFun h c
    have h1 : r₁ 1 = r₂ 1 := by simpa [hct.symm] using congrFun h t
    ext b; fin_cases b <;> [exact congrArg Fin.val h0; exact congrArg Fin.val h1]
@[simp] theorem twoQubitPauliEmbed_apply {n : ℕ} (c t : Fin n) (hct : c ≠ t)
    (r : Fin 2 → Fin 4) (i : Fin n) :
    twoQubitPauliEmbed c t hct r i = if i = c then r 0 else if i = t then r 1 else 0 := by rfl
private lemma mem_map_twoQubitPauliEmbed_iff {n : ℕ} (c t : Fin n) (hct : c ≠ t)
    (k : Fin n → Fin 4) :
    k ∈ Finset.univ.map (twoQubitPauliEmbed c t hct) ↔ ∀ i, i ≠ c → i ≠ t → k i = 0 := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨fun ⟨r, hr⟩ i hic hit ↦ by subst hr; simp [hic, hit], fun hk ↦ ⟨![k c, k t], ?_⟩⟩
  ext i; by_cases hic : i = c; · subst hic; simp
  · by_cases hit : i = t; · subst hit; simp [hct.symm]
    · simp [hic, hit, hk i hic hit]
/-- Embed a 2-qubit Pauli channel onto distinct wires `c, t : Fin n`, idle elsewhere. -/
def PauliChannel.liftTwoQubit {n : ℕ} (c t : Fin n) (hct : c ≠ t)
    (P : PauliChannel 2) : PauliChannel n where
  prob k := if k ∈ Finset.univ.map (twoQubitPauliEmbed c t hct) then P.prob ![k c, k t] else 0
@[simp] theorem PauliChannel.prob_liftTwoQubit {n : ℕ} (c t : Fin n) (hct : c ≠ t)
    (P : PauliChannel 2) (k : Fin n → Fin 4) : (P.liftTwoQubit c t hct).prob k =
      if ∀ i, i ≠ c → i ≠ t → k i = 0 then P.prob ![k c, k t] else 0 := by
  classical
  change (if k ∈ Finset.univ.map (twoQubitPauliEmbed c t hct) then P.prob ![k c, k t] else 0) = _
  by_cases h : ∀ i, i ≠ c → i ≠ t → k i = 0
  · rw [ite_eq_left_iff.mpr fun hm ↦ (hm ((mem_map_twoQubitPauliEmbed_iff c t hct k).mpr h)).elim,
      ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]
  · rw [ite_eq_right_iff.mpr fun hm ↦ (h ((mem_map_twoQubitPauliEmbed_iff c t hct k).mp hm)).elim,
      ite_eq_right_iff.mpr fun hn ↦ (h hn).elim]
/-- `PauliChannel.liftTwoQubit` preserves the identity weight `prob 0`. -/
theorem PauliChannel.prob_liftTwoQubit_zero {n : ℕ} (c t : Fin n) (hct : c ≠ t)
    (P : PauliChannel 2) : (P.liftTwoQubit c t hct).prob 0 = P.prob 0 := by
  rw [PauliChannel.prob_liftTwoQubit]; simp only [Pi.zero_apply, implies_true, ↓reduceIte]
  congr 1; ext b; fin_cases b <;> rfl
/-- `PauliChannel.liftTwoQubit` preserves validity of a 2-qubit Pauli channel. -/
theorem PauliChannel.isValid_liftTwoQubit {n : ℕ} (c t : Fin n) (hct : c ≠ t)
    {P : PauliChannel 2} (hP : P.IsValid) : (P.liftTwoQubit c t hct).IsValid := by
  rw [PauliChannel.isValid_iff]
  refine ⟨fun k ↦ by
    rw [PauliChannel.prob_liftTwoQubit]; split_ifs; exacts [P.prob_nonneg hP _, le_rfl], ?_⟩
  let S := Finset.univ.map (twoQubitPauliEmbed c t hct)
  have hsub : ∑ k : Fin n → Fin 4, (P.liftTwoQubit c t hct).prob k =
      ∑ k ∈ S, (P.liftTwoQubit c t hct).prob k :=
    (Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ by
      rw [PauliChannel.prob_liftTwoQubit, ite_eq_right_iff]
      exact fun hm ↦ (hk ((mem_map_twoQubitPauliEmbed_iff c t hct k).mpr hm)).elim).symm
  rw [hsub, Finset.sum_map]
  refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans ((PauliChannel.isValid_iff P).mp hP).2
  rw [PauliChannel.prob_liftTwoQubit, ite_eq_left_iff.mpr fun hn ↦
    (hn ((mem_map_twoQubitPauliEmbed_iff c t hct _).mp
      (Finset.mem_map_of_mem _ (Finset.mem_univ r)))).elim]
  congr 1; ext b; fin_cases b <;> simp [hct.symm]
/-- Error probability of an embedded 2-qubit Pauli channel is `alphaFactor n * errorProb P`. -/
theorem errorProb_liftTwoQubit {n : ℕ} (c t : Fin n) (hct : c ≠ t)
    {P : PauliChannel 2} (hP : P.IsValid) :
    errorProb (P.liftTwoQubit c t hct).toKrausChannel =
      alphaFactor n * errorProb P.toKrausChannel := by
  have hrel_n := pauliChannel_one_sub_prob_zero (P.isValid_liftTwoQubit c t hct hP)
  have hrel_2 := pauliChannel_one_sub_prob_zero hP
  rw [P.prob_liftTwoQubit_zero c t hct] at hrel_n
  have heq : ((2 ^ n : ℝ) + 1) / (2 ^ n : ℝ) * errorProb
      (P.liftTwoQubit c t hct).toKrausChannel = (5 / 4 : ℝ) * errorProb P.toKrausChannel :=
    hrel_n.symm.trans (hrel_2.trans (by norm_num))
  rw [alphaFactor_eq_div]
  have ht : (2 ^ n : ℝ) ≠ 0 := by positivity
  have ht1 : (2 ^ n : ℝ) + 1 ≠ 0 := by positivity
  exact mul_left_cancel₀ (by positivity : ((2 ^ n : ℝ) + 1) / (2 ^ n : ℝ) ≠ 0)
    (by rw [heq]; field_simp [ht, ht1])
/-- Average gate fidelity approximation for two adjacent embedded noisy CNOT Pauli channels. -/
theorem avgGateFidelity_two_noisy_cnot_channels_approx {n : ℕ}
    (c₀ t₀ c₁ t₁ : Fin n) (hc₀ : c₀ ≠ t₀) (hc₁ : c₁ ≠ t₁)
    {P₀ P₁ : PauliChannel 2} (hP₀ : P₀.IsValid) (hP₁ : P₁.IsValid) :
    let E₀ := (P₀.liftTwoQubit c₀ t₀ hc₀).toKrausChannel
    let E₁ := (P₁.liftTwoQubit c₁ t₁ hc₁).toKrausChannel
    let p₀ := errorProb P₀.toKrausChannel; let p₁ := errorProb P₁.toKrausChannel
    0 ≤ avgGateFidelity 1 (E₁.comp E₀) - (1 - errorProb E₀) * (1 - errorProb E₁) ∧
      avgGateFidelity 1 (E₁.comp E₀) - (1 - errorProb E₀) * (1 - errorProb E₁) ≤
        (1 + 1 / (2 : ℝ) ^ (n - 1)) * (alphaFactor n) ^ 2 * p₀ * p₁ := by
  intro E₀ E₁ p₀ p₁
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ Fin.elim0 (h0 ▸ c₀)
  obtain ⟨hlow, hhigh⟩ := avgGateFidelity_comp_pauliChannel_approx hn1
    (P₀.isValid_liftTwoQubit c₀ t₀ hc₀ hP₀) (P₁.isValid_liftTwoQubit c₁ t₁ hc₁ hP₁)
  refine ⟨hlow, hhigh.trans_eq ?_⟩
  change (1 + 1 / (2 : ℝ) ^ (n - 1)) * errorProb E₀ * errorProb E₁ = _
  rw [errorProb_liftTwoQubit c₀ t₀ hc₀ hP₀, errorProb_liftTwoQubit c₁ t₁ hc₁ hP₁]; ring
/-- Ideal `n`-qubit Clifford group element associated to a valid CNOT gate `g`. -/
noncomputable def cnotCliffordElem {n : ℕ} (g : CNOTGate n) (hg : g.IsValid) : cliffordGroup n :=
  let hC : CNOTCircuit.IsValid [g] :=
    (CNOTCircuit.isValid_iff [g]).mpr fun x hx ↦ (List.mem_singleton.mp hx) ▸ hg
  ⟨⟨cnotUnitary n g.ctrl g.target,
    cnotUnitary_mem_unitaryGroup ((CNOTGate.isValid_iff g).mp hg)⟩, by
    obtain ⟨_, hmem⟩ := cnotCircuitMatrix_mem_cliffordGroup hC
    convert hmem using 1; exact Subtype.ext (by simp)⟩
@[simp] theorem coe_cnotCliffordElem {n : ℕ} (g : CNOTGate n) (hg : g.IsValid) :
    (cnotCliffordElem g hg).1.1 = cnotUnitary n g.ctrl g.target := by rfl
/-- End-to-end average gate fidelity approximation for a two-gate noisy CNOT circuit. -/
theorem avgGateFidelity_two_noisy_cnot_approx {n : ℕ}
    (g₀ g₁ : CNOTGate n) (hg₀ : g₀.IsValid) (hg₁ : g₁.IsValid)
    {P₀ P₁ : PauliChannel 2} (hP₀ : P₀.IsValid) (hP₁ : P₁.IsValid) :
    let hc₀ := (CNOTGate.isValid_iff g₀).mp hg₀; let hc₁ := (CNOTGate.isValid_iff g₁).mp hg₁
    let E₀ := (P₀.liftTwoQubit g₀.ctrl g₀.target hc₀).toKrausChannel
    let E₁ := (P₁.liftTwoQubit g₁.ctrl g₁.target hc₁).toKrausChannel
    let E_circuit := (KrausChannel.ofUnitary (cnotUnitary n g₁.ctrl g₁.target)).comp
      (E₁.comp ((KrausChannel.ofUnitary (cnotUnitary n g₀.ctrl g₀.target)).comp E₀))
    let p₀ := errorProb P₀.toKrausChannel; let p₁ := errorProb P₁.toKrausChannel
    0 ≤ avgGateFidelity (cnotCircuitMatrix n [g₀, g₁]) E_circuit -
        (1 - errorProb E₀) * (1 - errorProb E₁) ∧
      avgGateFidelity (cnotCircuitMatrix n [g₀, g₁]) E_circuit -
        (1 - errorProb E₀) * (1 - errorProb E₁) ≤
        (1 + 1 / (2 : ℝ) ^ (n - 1)) * (alphaFactor n) ^ 2 * p₀ * p₁ := by
  intro hc₀ hc₁ E₀ E₁ E_circuit p₀ p₁
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ Fin.elim0 (h0 ▸ g₀.ctrl)
  let U₀ := cnotCliffordElem g₀ hg₀; let U₁ := cnotCliffordElem g₁ hg₁
  let Q₀ := P₀.liftTwoQubit g₀.ctrl g₀.target hc₀; let Q₁ := P₁.liftTwoQubit g₁.ctrl g₁.target hc₁
  have hQ₀ := P₀.isValid_liftTwoQubit g₀.ctrl g₀.target hc₀ hP₀
  have hQ₁ := P₁.isValid_liftTwoQubit g₁.ctrl g₁.target hc₁ hP₁
  have hfid_eq : avgGateFidelity (cnotCircuitMatrix n [g₀, g₁]) E_circuit =
      avgGateFidelity 1 (((Q₁.cliffordConj U₀⁻¹).toKrausChannel).comp Q₀.toKrausChannel) := by
    rw [show cnotCircuitMatrix n [g₀, g₁] = (U₁ * U₀).1.1 by simp [U₀, U₁]]
    exact (avgGateFidelity_consecutive_clifford U₀ U₁ hQ₀ hQ₁).1
  obtain ⟨hlow, hhigh⟩ := avgGateFidelity_comp_pauliChannel_approx hn1 hQ₀
    (Q₁.isValid_cliffordConj U₀⁻¹ hQ₁)
  rw [hfid_eq]; rw [errorProb_cliffordConj U₀⁻¹ hQ₁] at hlow hhigh
  refine ⟨hlow, hhigh.trans_eq ?_⟩
  change (1 + 1 / (2 : ℝ) ^ (n - 1)) * errorProb E₀ * errorProb E₁ = _
  rw [errorProb_liftTwoQubit g₀.ctrl g₀.target hc₀ hP₀,
    errorProb_liftTwoQubit g₁.ctrl g₁.target hc₁ hP₁]; ring
/-- Multi-gate noisy CNOT circuit cost `Cost(E_c) = 1 - ∏_i (1 - alphaFactor n * p_i)`. -/
noncomputable def noisyCNOTCircuitCost (n : ℕ) (ps : List ℝ) : ℝ :=
  1 - (ps.map fun p ↦ 1 - alphaFactor n * p).prod
theorem noisyCNOTCircuitCost_def (n : ℕ) (ps : List ℝ) :
    noisyCNOTCircuitCost n ps = 1 - (ps.map fun p ↦ 1 - alphaFactor n * p).prod := by rfl
@[simp] theorem noisyCNOTCircuitCost_eq_circuitCost (n : ℕ) (ps : List ℝ) :
    noisyCNOTCircuitCost n ps = circuitCost n ps := by
  rw [noisyCNOTCircuitCost_def, circuitCost_def]
theorem noisyCNOTCircuitCost_eq_noisyGateCost (n : ℕ) (ps : List ℝ) :
    noisyCNOTCircuitCost n ps = noisyGateCost (ps.map fun p ↦ alphaFactor n * p) := by
  rw [noisyCNOTCircuitCost_def, noisyGateCost_def, List.map_map, Function.comp_def]
/-- Quantum channel of an `m`-gate noisy CNOT circuit given `(g_i, hg_i, P_i)` pairs. -/
noncomputable def composeNoisyCNOTCircuit (n : ℕ)
    (gates : List ({ g : CNOTGate n // g.IsValid } × PauliChannel 2)) :
    KrausChannel (Fin n → ZMod 2) :=
  composeNoisyCliffordGates n (gates.map fun x ↦ (cnotCliffordElem x.1.1 x.1.2,
    x.2.liftTwoQubit x.1.1.ctrl x.1.1.target ((CNOTGate.isValid_iff x.1.1).mp x.1.2)))
theorem composeNoisyCNOTCircuit_def (n : ℕ)
    (gates : List ({ g : CNOTGate n // g.IsValid } × PauliChannel 2)) :
    composeNoisyCNOTCircuit n gates = composeNoisyCliffordGates n (gates.map fun x ↦
      (cnotCliffordElem x.1.1 x.1.2, x.2.liftTwoQubit x.1.1.ctrl x.1.1.target
        ((CNOTGate.isValid_iff x.1.1).mp x.1.2))) := by rfl
private lemma composeCliffordUnitaries_cnotGates (n : ℕ)
    (gates : List ({ g : CNOTGate n // g.IsValid } × PauliChannel 2)) :
    (composeCliffordUnitaries n (gates.map fun x ↦ (cnotCliffordElem x.1.1 x.1.2,
      x.2.liftTwoQubit x.1.1.ctrl x.1.1.target ((CNOTGate.isValid_iff x.1.1).mp x.1.2)))).1.1 =
      cnotCircuitMatrix n (gates.map fun x ↦ x.1.1) := by
  induction gates with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, composeCliffordUnitaries_cons, cnotCircuitMatrix_cons]
    change (composeCliffordUnitaries n _).1.1 * (cnotCliffordElem x.1.1 x.1.2).1.1 = _
    rw [ih, coe_cnotCliffordElem]
/-- Multi-gate noisy CNOT circuit pushing and cost theorem. -/
theorem composeNoisyCNOTCircuit_push_and_cost (n : ℕ)
    (gates : List ({ g : CNOTGate n // g.IsValid } × PauliChannel 2))
    (hgates : ∀ x ∈ gates, x.2.IsValid) :
    ∃ Qs : List (PauliChannel n),
      Qs.length = gates.length ∧ (∀ Q ∈ Qs, Q.IsValid) ∧
        noisyGateCost (Qs.map fun Q ↦ errorProb Q.toKrausChannel) =
          noisyCNOTCircuitCost n (gates.map fun x ↦ errorProb x.2.toKrausChannel) ∧
        ∀ ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ,
          (composeNoisyCNOTCircuit n gates).apply ρ =
            ((KrausChannel.ofUnitary (cnotCircuitMatrix n (gates.map fun x ↦ x.1.1))).comp
              (composePauliChannels n Qs)).apply ρ := by
  let cgates := gates.map fun x ↦ (cnotCliffordElem x.1.1 x.1.2,
    x.2.liftTwoQubit x.1.1.ctrl x.1.1.target ((CNOTGate.isValid_iff x.1.1).mp x.1.2))
  have hcgates : ∀ g ∈ cgates, g.2.IsValid := fun g hg ↦ by
    rcases List.mem_map.mp hg with ⟨x, hx, rfl⟩
    exact x.2.isValid_liftTwoQubit x.1.1.ctrl x.1.1.target
      ((CNOTGate.isValid_iff x.1.1).mp x.1.2) (hgates x hx)
  obtain ⟨Qs, hlen, hvalid, herr, happl⟩ :=
    exists_pauliChannels_composeNoisyCliffordGates n cgates hcgates
  refine ⟨Qs, by simpa [cgates] using hlen, hvalid, ?_, fun ρ ↦ ?_⟩
  · rw [herr, noisyCNOTCircuitCost_eq_noisyGateCost]
    simp only [cgates, List.map_map, Function.comp_def]
    congr 1; exact List.map_congr_left fun x hx ↦ errorProb_liftTwoQubit x.1.1.ctrl x.1.1.target
      ((CNOTGate.isValid_iff x.1.1).mp x.1.2) (hgates x hx)
  · rw [composeNoisyCNOTCircuit_def, happl ρ, composeCliffordUnitaries_cnotGates]
/-- Hardware-weighted CNOT circuit cost evaluating `circuitCost n` on edge error weights. -/
noncomputable def hardwareCNOTCircuitCost {n : ℕ} (G : HardwareGraph (Fin n))
    (C : CNOTCircuit n) : ℝ := circuitCost n (C.map fun g ↦ G.weight g.ctrl g.target)
theorem hardwareCNOTCircuitCost_def {n : ℕ} (G : HardwareGraph (Fin n)) (C : CNOTCircuit n) :
    hardwareCNOTCircuitCost G C = circuitCost n (C.map fun g ↦ G.weight g.ctrl g.target) := by rfl
@[simp] theorem hardwareCNOTCircuitCost_nil {n : ℕ} (G : HardwareGraph (Fin n)) :
    hardwareCNOTCircuitCost G [] = 0 := by simp [hardwareCNOTCircuitCost_def]
@[simp] theorem hardwareCNOTCircuitCost_cons {n : ℕ} (G : HardwareGraph (Fin n))
    (g : CNOTGate n) (C : CNOTCircuit n) : hardwareCNOTCircuitCost G (g :: C) =
      1 - (1 - alphaFactor n * G.weight g.ctrl g.target) * (1 - hardwareCNOTCircuitCost G C) := by
  simp [hardwareCNOTCircuitCost_def]
theorem hardwareCNOTCircuitCost_append {n : ℕ} (G : HardwareGraph (Fin n))
    (C₁ C₂ : CNOTCircuit n) : hardwareCNOTCircuitCost G (C₁ ++ C₂) =
      1 - (1 - hardwareCNOTCircuitCost G C₁) * (1 - hardwareCNOTCircuitCost G C₂) := by
  simp only [hardwareCNOTCircuitCost_def, List.map_append, circuitCost_append]
/-- `[0, 1]` range for `hardwareCNOTCircuitCost` when coupling weights lie in `[0, 4 / 5]`. -/
theorem hardwareCNOTCircuitCost_bounds {n : ℕ} (G : HardwareGraph (Fin n))
    (hG : ∀ u v, G.graph.Adj u v → 0 ≤ G.weight u v ∧ G.weight u v ≤ 4 / 5)
    {C : CNOTCircuit n} (hC : IsAllowedCNOTCircuit G.graph C) :
    0 ≤ hardwareCNOTCircuitCost G C ∧ hardwareCNOTCircuitCost G C ≤ 1 := by
  rw [hardwareCNOTCircuitCost_def]
  have hps : ∀ p ∈ C.map (fun g ↦ G.weight g.ctrl g.target), 0 ≤ p ∧ p ≤ 4 / 5 := by
    intro p hp; rcases List.mem_map.mp hp with ⟨g, hg, rfl⟩
    exact hG g.ctrl g.target ((isAllowedCNOTCircuit_iff.mp hC) g hg)
  exact ⟨circuitCost_nonneg n _ hps, circuitCost_le_one n _ hps⟩
/-- `[0, 1]` range for `hardwareCNOTCircuitCost` with positive edge weights at most `1 / 10`. -/
theorem hardwareCNOTCircuitCost_bounds_of_bounded {n : ℕ} (G : HardwareGraph (Fin n))
    (hG : G.HasBoundedPositiveWeights (1 / 10))
    {C : CNOTCircuit n} (hC : IsAllowedCNOTCircuit G.graph C) :
    0 ≤ hardwareCNOTCircuitCost G C ∧ hardwareCNOTCircuitCost G C ≤ 1 := by
  refine hardwareCNOTCircuitCost_bounds G (fun u v hadj ↦ ?_) hC
  obtain ⟨hpos, hle⟩ := (HardwareGraph.hasBoundedPositiveWeights_iff.mp hG) u v hadj
  exact ⟨hpos.le, by linarith⟩
/-- `[0, 1]` range guarantee for allowed CNOT circuits on IBM's fake Nairobi (`Fin 7`). -/
theorem ibmNairobi_hardwareCNOTCircuitCost_bounds {C : CNOTCircuit 7}
    (hC : IsAllowedCNOTCircuit ibmNairobi.graph C) :
    0 ≤ hardwareCNOTCircuitCost ibmNairobi C ∧ hardwareCNOTCircuitCost ibmNairobi C ≤ 1 :=
  hardwareCNOTCircuitCost_bounds_of_bounded ibmNairobi ibmNairobi_weights_bounded hC
/-- `[0, 1]` range guarantee for allowed CNOT circuits on IBM's fake Guadalupe (`Fin 16`). -/
theorem ibmGuadalupe_hardwareCNOTCircuitCost_bounds {C : CNOTCircuit 16}
    (hC : IsAllowedCNOTCircuit ibmGuadalupe.graph C) :
    0 ≤ hardwareCNOTCircuitCost ibmGuadalupe C ∧ hardwareCNOTCircuitCost ibmGuadalupe C ≤ 1 :=
  hardwareCNOTCircuitCost_bounds_of_bounded ibmGuadalupe ibmGuadalupe_weights_bounded hC
/-- `[0, 1]` range guarantee for allowed CNOT circuits on IBM's fake Cairo (`Fin 27`). -/
theorem ibmCairo_hardwareCNOTCircuitCost_bounds {C : CNOTCircuit 27}
    (hC : IsAllowedCNOTCircuit ibmCairo.graph C) :
    0 ≤ hardwareCNOTCircuitCost ibmCairo C ∧ hardwareCNOTCircuitCost ibmCairo C ≤ 1 :=
  hardwareCNOTCircuitCost_bounds_of_bounded ibmCairo ibmCairo_weights_bounded hC
end NoisyCNOTCircuitCost

end Papers.arxiv_2405_19891
