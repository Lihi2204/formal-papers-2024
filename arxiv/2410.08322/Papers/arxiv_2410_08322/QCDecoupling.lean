module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krumnow, Zoltán Zimborás, Jens
   Eisert, "Extendibility of fermionic states and rigorous ground state approximations of
   interacting fermionic systems", arXiv:2410.08322 (v1), https://arxiv.org/abs/2410.08322.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Papers.arxiv_2410_08322.ICPOVMDistortion
public import Papers.arxiv_2410_08322.PostMeasurementState
public import Papers.arxiv_2410_08322.SamplingWithoutReplacement
public import TauCeti.Analysis.Matrix.Entropy

/-!
# One-Sided Quantum-Classical Decoupling

Formalizes conditional single-site von Neumann entropy, quantum-classical information gain, the
one-sided quantum-classical correlation bound via Holevo–Pinsker and 4-design POVM distortion, and
the sampling-without-replacement telescoping decoupling inequality in `arXiv:2410.08322v1`, proved
under standard Lean axioms.

## Main declarations

- `condSiteEntropy`: outcome-averaged single-site von Neumann entropy conditioned on measuring a
  subset `C : Finset V` with local POVM `M`.
- `qcInfoGain`: one-step quantum-classical information gain at site `i` from measuring site `j`
  after `C`.
- `qcInfoGain_nonneg`: nonnegativity of `qcInfoGain` via concavity of von Neumann entropy.
- `sum_condProbC_mul_schattenNorm_sub_le_qcInfoGain`: bounds the outcome-averaged two-site
  correlation trace norm by `K * √(2 * qcInfoGain M ρ i j C)` for any POVM with one-sided
  distortion constant `K`.
- `qc_decoupling_expectation`, `qc_decoupling_expectation_le_log`: sampling-without-replacement
  telescoping decoupling inequality for `qcInfoGain`.
- `schattenNorm_one_twoSiteRdm_sub_sepApproxState_le_indicator`,
  `schattenNorm_one_twoSiteRdm_sub_sepApproxState_le_qcInfoGain`: indicator-form two-site
  approximation bounds for `sepApproxState`.

## Source correspondence

- `FermionicDeFinetti.tex`, Section 4 (`thm:special_distinguish_psa`) and Appendix B.1–B.3
  (`lm:decoupling_star`, `sec:spin_star`, proof of `thm:gen_distinguish_psa`,
  `sec:Special case: complete bipartite graphs`) in `arXiv:2410.08322v1`.

## Formalization notes

None.
-/

public section
noncomputable section

open scoped Matrix Kronecker ComplexOrder MatrixOrder BigOperators

namespace Papers.arxiv_2410_08322

/-! ### 1. Conditional Single-Site Entropy and Quantum-Classical Information Gain -/

section CondEntropyAndInfoGain
variable {V S Ω : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Fintype Ω]

/-- Conditional single-site von Neumann entropy at site `i` given measurement of `C : Finset V`
with local POVM `M : Ω → Matrix S S ℂ`, equal to `0` when `i ∈ C` and
`∑ y : C → Ω, condProbC M ρ C y * S(condSiteState M ρ i C y)` otherwise. -/
def condSiteEntropy (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ) (i : V)
    (C : Finset V) : ℝ :=
  if i ∈ C then 0
  else ∑ y : C → Ω, condProbC M ρ C y * (condSiteState M ρ i C y).vonNeumannEntropy

/-- Definitional expansion of `condSiteEntropy`. -/
theorem condSiteEntropy_def (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ) (i : V)
    (C : Finset V) :
    condSiteEntropy M ρ i C =
      if i ∈ C then 0
      else ∑ y : C → Ω, condProbC M ρ C y * (condSiteState M ρ i C y).vonNeumannEntropy := by
  rw [condSiteEntropy]

/-- On a measured site `i ∈ C`, `condSiteEntropy` vanishes. -/
@[simp] theorem condSiteEntropy_of_mem (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ)
    {i : V} {C : Finset V} (hi : i ∈ C) :
    condSiteEntropy M ρ i C = 0 := by
  simp [condSiteEntropy_def, hi]

/-- On an unmeasured site `i ∉ C`, `condSiteEntropy` expands as the outcome-weighted average of
single-site von Neumann entropies. -/
theorem condSiteEntropy_of_notMem (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ)
    {i : V} {C : Finset V} (hi : i ∉ C) :
    condSiteEntropy M ρ i C =
      ∑ y : C → Ω, condProbC M ρ C y * (condSiteState M ρ i C y).vonNeumannEntropy := by
  simp [condSiteEntropy_def, hi]

/-- On the empty conditioning set, `condSiteEntropy` equals the marginal von Neumann entropy
`(singleSiteRdm ρ i).vonNeumannEntropy`. -/
theorem condSiteEntropy_empty {M : Ω → Matrix S S ℂ} {ρ : Matrix (V → S) (V → S) ℂ}
    (hρ : ρ.IsDensityMatrix) (i : V) :
    condSiteEntropy M ρ i ∅ = (singleSiteRdm ρ i).vonNeumannEntropy := by
  rw [condSiteEntropy_of_notMem M ρ (Finset.notMem_empty i), Fintype.sum_unique,
    condProbC_empty hρ default, one_mul, condSiteState_empty hρ i default]

/-- `condSiteEntropy` is nonnegative for positive semidefinite POVM effects and any density matrix
`ρ`. -/
theorem condSiteEntropy_nonneg {M : Ω → Matrix S S ℂ} (hM : ∀ ω, (M ω).PosSemidef)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) (i : V) (C : Finset V) :
    0 ≤ condSiteEntropy M ρ i C := by
  rw [condSiteEntropy_def]
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun y _ ↦
      mul_nonneg (condProbC_nonneg hM hρ.posSemidef C y)
        (condSiteState_isDensityMatrix hM hρ i C y).vonNeumannEntropy_nonneg

/-- `condSiteEntropy` is bounded above by `Real.log (Fintype.card S)` for any POVM `M` and density
matrix `ρ`. -/
theorem condSiteEntropy_le_log_card {M : Ω → Matrix S S ℂ} (hM : Matrix.IsPOVM M)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) (i : V) (C : Finset V) :
    condSiteEntropy M ρ i C ≤ Real.log (Fintype.card S) := by
  have : Nonempty S := ⟨hρ.nonempty.some i⟩
  rw [condSiteEntropy_def]
  split_ifs
  · exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  · calc ∑ y : C → Ω, condProbC M ρ C y * (condSiteState M ρ i C y).vonNeumannEntropy
        ≤ ∑ y : C → Ω, condProbC M ρ C y * Real.log (Fintype.card S) :=
          Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left
              (condSiteState_isDensityMatrix hM.1 hρ i C y).vonNeumannEntropy_le_log_card
              (condProbC_nonneg hM.1 hρ.posSemidef C y)
      _ = Real.log (Fintype.card S) := by
          rw [← Finset.sum_mul, sum_condProbC_eq_one hM.2 hρ C, one_mul]

/-- One-sided quantum-classical information gain at site `i` upon additionally measuring site `j`
after `C : Finset V`: equals `0` if `i ∈ C` or `j ∈ C`, and
`condSiteEntropy M ρ i C - condSiteEntropy M ρ i (insert j C)` otherwise. -/
def qcInfoGain (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ) (i j : V)
    (C : Finset V) : ℝ :=
  if i ∈ C ∨ j ∈ C then 0
  else condSiteEntropy M ρ i C - condSiteEntropy M ρ i (insert j C)

/-- Definitional expansion of `qcInfoGain`. -/
theorem qcInfoGain_def (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ) (i j : V)
    (C : Finset V) :
    qcInfoGain M ρ i j C =
      if i ∈ C ∨ j ∈ C then 0
      else condSiteEntropy M ρ i C - condSiteEntropy M ρ i (insert j C) := by
  rw [qcInfoGain]

/-- `qcInfoGain M ρ i j C` vanishes when `i ∈ C` or `j ∈ C`. -/
theorem qcInfoGain_eq_zero_of_mem (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ)
    {i j : V} {C : Finset V} (h : i ∈ C ∨ j ∈ C) :
    qcInfoGain M ρ i j C = 0 := by
  simp [qcInfoGain_def, h]

/-- `qcInfoGain M ρ i j C` vanishes when `i ∈ C`. -/
@[simp] theorem qcInfoGain_of_mem_left (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ)
    {i : V} (j : V) {C : Finset V} (hi : i ∈ C) :
    qcInfoGain M ρ i j C = 0 :=
  qcInfoGain_eq_zero_of_mem M ρ (Or.inl hi)

/-- `qcInfoGain M ρ i j C` vanishes when `j ∈ C`. -/
@[simp] theorem qcInfoGain_of_mem_right (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ)
    (i : V) {j : V} {C : Finset V} (hj : j ∈ C) :
    qcInfoGain M ρ i j C = 0 :=
  qcInfoGain_eq_zero_of_mem M ρ (Or.inr hj)

/-- When `i ∉ C` and `j ∉ C`, `qcInfoGain M ρ i j C` equals the entropy drop
`condSiteEntropy M ρ i C - condSiteEntropy M ρ i (insert j C)`. -/
theorem qcInfoGain_of_notMem (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ)
    {i j : V} {C : Finset V} (hi : i ∉ C) (hj : j ∉ C) :
    qcInfoGain M ρ i j C = condSiteEntropy M ρ i C - condSiteEntropy M ρ i (insert j C) := by
  simp [qcInfoGain_def, hi, hj]

end CondEntropyAndInfoGain

/-! ### 2. One-Sided Quantum-Classical Correlation Inequality -/

section OneSidedCorrelation
variable {V S Ω : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Fintype Ω]

omit [DecidableEq S] in
private lemma partialTraceRight_sum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (S × S) (S × S) ℂ) :
    (∑ r ∈ s, f r).partialTraceRight = ∑ r ∈ s, (f r).partialTraceRight := by
  classical
  induction s using Finset.induction_on with
  | empty => ext a b; simp [Matrix.partialTraceRight_apply]
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Matrix.partialTraceRight_add, ih, Finset.sum_insert ha]

private def qcWeight (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ)
    (j : V) (C : Finset V) (y : C → Ω) (r : Ω) : ℝ :=
  condProbC M ρ (insert j C) (extendSite j C y r) / condProbC M ρ C y

omit [Fintype Ω] in
private lemma qcWeight_nonneg {M : Ω → Matrix S S ℂ} (hM : ∀ ω, (M ω).PosSemidef)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.PosSemidef) (j : V) (C : Finset V)
    (y : C → Ω) (r : Ω) :
    0 ≤ qcWeight M ρ j C y r :=
  div_nonneg (condProbC_nonneg hM hρ _ _) (condProbC_nonneg hM hρ C y)

private lemma sum_qcWeight_eq_one {M : Ω → Matrix S S ℂ} (hM : ∑ ω, M ω = 1)
    (ρ : Matrix (V → S) (V → S) ℂ) {C : Finset V} {j : V} (hj : j ∉ C)
    {y : C → Ω} (hy : condProbC M ρ C y ≠ 0) :
    ∑ r : Ω, qcWeight M ρ j C y r = 1 := by
  simp only [qcWeight, ← Finset.sum_div, sum_extendSite_condProbC hM ρ hj y, div_self hy]

private lemma sum_qcWeight_smul_condSiteState {M : Ω → Matrix S S ℂ} (hM : Matrix.IsPOVM M)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix)
    {C : Finset V} {i j : V} (hi : i ∉ C) (hj : j ∉ C) (hij : i ≠ j)
    {y : C → Ω} (hy : condProbC M ρ C y ≠ 0) :
    ∑ r : Ω, qcWeight M ρ j C y r •
        condSiteState M ρ i (insert j C) (extendSite j C y r) =
      condSiteState M ρ i C y := by
  have hi' : i ∉ insert j C := by simp [hij, hi]
  have hterm (r : Ω) :
      qcWeight M ρ j C y r • condSiteState M ρ i (insert j C) (extendSite j C y r) =
        (condProbC M ρ C y)⁻¹ •
          (twoSiteRdm (postMeasUnnorm M ρ C y) i j hij *
            ((1 : Matrix S S ℂ) ⊗ₖ M r)).partialTraceRight := by
    rw [qcWeight, div_eq_inv_mul, mul_smul,
      condProbC_smul_condSiteState_of_notMem hM.1 hρ.posSemidef hi' (extendSite j C y r),
      partialTraceRight_twoSiteRdm_postMeasUnnorm_mul_one_kronecker hM.1 ρ hi hj hij y r]
  simp_rw [hterm, ← Finset.smul_sum, ← partialTraceRight_sum, ← Finset.mul_sum]
  have hkr : (∑ r : Ω, ((1 : Matrix S S ℂ) ⊗ₖ M r)) = (1 : Matrix (S × S) (S × S) ℂ) := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
    rw [← Matrix.sum_apply, hM.2]
    by_cases hp1 : p.1 = q.1 <;> by_cases hp2 : p.2 = q.2 <;>
      simp [Matrix.one_apply, Prod.ext_iff, hp1, hp2]
  rw [hkr, Matrix.mul_one, twoSiteRdm_partialTraceRight, condSiteState_def,
    ite_eq_right_iff.mpr (fun hh ↦ absurd hh (not_or.mpr ⟨hi, hy⟩))]

private lemma icOneSidedBlock_condTwoSiteState_sub {M : Ω → Matrix S S ℂ} (hM : Matrix.IsPOVM M)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix)
    {C : Finset V} {i j : V} (hi : i ∉ C) (hj : j ∉ C) (hij : i ≠ j)
    {y : C → Ω} (hy : condProbC M ρ C y ≠ 0) (r : Ω) :
    icOneSidedBlock M
        (condTwoSiteState M ρ i j hij C y -
          condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y) r =
      qcWeight M ρ j C y r •
        (condSiteState M ρ i (insert j C) (extendSite j C y r) - condSiteState M ρ i C y) := by
  have hi' : i ∉ insert j C := by simp [hij, hi]
  have hsub :
      icOneSidedBlock M
          (condTwoSiteState M ρ i j hij C y -
            condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y) r =
        icOneSidedBlock M (condTwoSiteState M ρ i j hij C y) r -
          icOneSidedBlock M (condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y) r := by
    ext a₁ a₂; simp [icOneSidedBlock_apply, sub_mul, Finset.sum_sub_distrib]
  have hA :
      icOneSidedBlock M (condTwoSiteState M ρ i j hij C y) r =
        qcWeight M ρ j C y r • condSiteState M ρ i (insert j C) (extendSite j C y r) := by
    rw [icOneSidedBlock_def, condTwoSiteState_def,
      ite_eq_right_iff.mpr (fun hh ↦ absurd hh (not_or.mpr ⟨hi, not_or.mpr ⟨hj, hy⟩⟩)),
      Matrix.smul_mul, Matrix.partialTraceRight_smul,
      partialTraceRight_twoSiteRdm_postMeasUnnorm_mul_one_kronecker hM.1 ρ hi hj hij y r,
      ← condProbC_smul_condSiteState_of_notMem hM.1 hρ.posSemidef hi' (extendSite j C y r),
      smul_smul, ← div_eq_inv_mul, ← qcWeight]
  have hB :
      icOneSidedBlock M (condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y) r =
        qcWeight M ρ j C y r • condSiteState M ρ i C y := by
    rw [icOneSidedBlock_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.partialTraceRight_kronecker]
    have htr : (condSiteState M ρ j C y * M r).trace = (qcWeight M ρ j C y r : ℂ) := by
      rw [condSiteState_def, ite_eq_right_iff.mpr (fun hh ↦ absurd hh (not_or.mpr ⟨hj, hy⟩)),
        Matrix.smul_mul, Matrix.trace_smul,
        trace_singleSiteRdm_postMeasUnnorm_mul hM.1 hρ.isHermitian hj y r,
        Complex.real_smul, qcWeight, div_eq_inv_mul]
      push_cast; rfl
    rw [htr]; ext a₁ a₂; simp [Complex.real_smul]
  rw [hsub, hA, hB, smul_sub]

private def qcHolevoFiber (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ)
    (i j : V) (C : Finset V) (y : C → Ω) : ℝ :=
  condProbC M ρ C y * (condSiteState M ρ i C y).vonNeumannEntropy -
    ∑ r : Ω, condProbC M ρ (insert j C) (extendSite j C y r) *
      (condSiteState M ρ i (insert j C) (extendSite j C y r)).vonNeumannEntropy

private lemma sum_qcHolevoFiber_eq_qcInfoGain (M : Ω → Matrix S S ℂ)
    (ρ : Matrix (V → S) (V → S) ℂ) {C : Finset V} {i j : V}
    (hi : i ∉ C) (hj : j ∉ C) (hij : i ≠ j) :
    ∑ y : C → Ω, qcHolevoFiber M ρ i j C y = qcInfoGain M ρ i j C := by
  have hi' : i ∉ insert j C := by simp [hij, hi]
  rw [qcInfoGain_of_notMem M ρ hi hj, condSiteEntropy_of_notMem M ρ hi,
    condSiteEntropy_of_notMem M ρ hi']
  have hins :
      (∑ y' : ↥(insert j C) → Ω,
          condProbC M ρ (insert j C) y' *
            (condSiteState M ρ i (insert j C) y').vonNeumannEntropy) =
        ∑ y : C → Ω, ∑ r : Ω,
          condProbC M ρ (insert j C) (extendSite j C y r) *
            (condSiteState M ρ i (insert j C) (extendSite j C y r)).vonNeumannEntropy := by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (extendSiteEquiv (Ω := Ω) hj)
      (fun p : (C → Ω) × Ω ↦ condProbC M ρ (insert j C) (extendSite j C p.1 p.2) *
        (condSiteState M ρ i (insert j C) (extendSite j C p.1 p.2)).vonNeumannEntropy)
      (fun y' : ↥(insert j C) → Ω ↦ condProbC M ρ (insert j C) y' *
        (condSiteState M ρ i (insert j C) y').vonNeumannEntropy)
      fun p ↦ by simp [extendSiteEquiv_apply]).symm
  rw [hins, ← Finset.sum_sub_distrib]; rfl

private lemma qcHolevoFiber_eq_zero_of_condProbC_eq_zero {M : Ω → Matrix S S ℂ}
    (hM : Matrix.IsPOVM M)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.PosSemidef) {C : Finset V} {i j : V} (hj : j ∉ C)
    {y : C → Ω} (hy0 : condProbC M ρ C y = 0) :
    qcHolevoFiber M ρ i j C y = 0 := by
  have hr0 : ∀ r : Ω, condProbC M ρ (insert j C) (extendSite j C y r) = 0 := by
    have hsum : ∑ r : Ω, condProbC M ρ (insert j C) (extendSite j C y r) = 0 := by
      rw [sum_extendSite_condProbC hM.2 ρ hj y, hy0]
    exact fun r ↦ (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦
      condProbC_nonneg hM.1 hρ _ _).mp hsum r (Finset.mem_univ r)
  simp [qcHolevoFiber, hy0, hr0]

private lemma qcHolevoFiber_eq_mul_holevo {M : Ω → Matrix S S ℂ}
    {ρ : Matrix (V → S) (V → S) ℂ} {C : Finset V} (i j : V)
    {y : C → Ω} (hy : condProbC M ρ C y ≠ 0) :
    qcHolevoFiber M ρ i j C y =
      condProbC M ρ C y *
        ((condSiteState M ρ i C y).vonNeumannEntropy -
          ∑ r : Ω, qcWeight M ρ j C y r *
            (condSiteState M ρ i (insert j C) (extendSite j C y r)).vonNeumannEntropy) := by
  rw [qcHolevoFiber, mul_sub, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [qcWeight, ← mul_assoc, mul_div_cancel₀ _ hy]

private lemma qcHolevoFiber_nonneg {M : Ω → Matrix S S ℂ} (hM : Matrix.IsPOVM M)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix)
    {C : Finset V} {i j : V} (hi : i ∉ C) (hj : j ∉ C) (hij : i ≠ j) (y : C → Ω) :
    0 ≤ qcHolevoFiber M ρ i j C y := by
  by_cases hy : condProbC M ρ C y = 0
  · rw [qcHolevoFiber_eq_zero_of_condProbC_eq_zero hM hρ.posSemidef hj hy]
  · rw [qcHolevoFiber_eq_mul_holevo i j hy]
    refine mul_nonneg (condProbC_nonneg hM.1 hρ.posSemidef C y) (sub_nonneg.mpr ?_)
    rw [← sum_qcWeight_smul_condSiteState hM hρ hi hj hij hy]
    exact Matrix.sum_mul_vonNeumannEntropy_le Finset.univ
      (fun r _ ↦ qcWeight_nonneg hM.1 hρ.posSemidef j C y r)
      (sum_qcWeight_eq_one hM.2 ρ hj hy)
      fun r _ ↦ (condSiteState_isDensityMatrix hM.1 hρ i (insert j C) _).posSemidef

/-- `qcInfoGain M ρ i j C` is nonnegative for any POVM `M` and density matrix `ρ`. -/
theorem qcInfoGain_nonneg {M : Ω → Matrix S S ℂ} (hM : Matrix.IsPOVM M)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) (i j : V) (C : Finset V) :
    0 ≤ qcInfoGain M ρ i j C := by
  by_cases hmem : i ∈ C ∨ j ∈ C
  · rw [qcInfoGain_eq_zero_of_mem M ρ hmem]
  · push Not at hmem
    rcases hmem with ⟨hi, hj⟩
    by_cases hij : i = j
    · subst hij
      rw [qcInfoGain_of_notMem M ρ hi hj,
        condSiteEntropy_of_mem M ρ (Finset.mem_insert_self i C), sub_zero]
      exact condSiteEntropy_nonneg hM.1 hρ i C
    · rw [← sum_qcHolevoFiber_eq_qcInfoGain M ρ hi hj hij]
      exact Finset.sum_nonneg fun y _ ↦ qcHolevoFiber_nonneg hM hρ hi hj hij y

/-- Per-outcome one-sided quantum-classical Pinsker inequality: when `i ∉ C`, `j ∉ C`, `i ≠ j`, and
`condProbC M ρ C y ≠ 0`, the trace-norm sum of `icOneSidedBlock` on the conditional correlation
operator is bounded by `√(2 * Holevo)`. -/
theorem sum_schattenNorm_icOneSidedBlock_le_sqrt_holevo {M : Ω → Matrix S S ℂ}
    (hM : Matrix.IsPOVM M)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix)
    {C : Finset V} {i j : V} (hi : i ∉ C) (hj : j ∉ C) (hij : i ≠ j)
    {y : C → Ω} (hy : condProbC M ρ C y ≠ 0) :
    ∑ r : Ω, Matrix.schattenNorm 1
        (icOneSidedBlock M
          (condTwoSiteState M ρ i j hij C y -
            condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y) r) ≤
      Real.sqrt (2 * ((condSiteState M ρ i C y).vonNeumannEntropy -
        ∑ r : Ω, (condProbC M ρ (insert j C) (extendSite j C y r) / condProbC M ρ C y) *
          (condSiteState M ρ i (insert j C) (extendSite j C y r)).vonNeumannEntropy)) := by
  have havg := sum_qcWeight_smul_condSiteState hM hρ hi hj hij hy
  have hterm (r : Ω) :
      Matrix.schattenNorm 1
          (icOneSidedBlock M
            (condTwoSiteState M ρ i j hij C y -
              condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y) r) =
        qcWeight M ρ j C y r *
          Matrix.schattenNorm 1
            (condSiteState M ρ i (insert j C) (extendSite j C y r) -
              ∑ z : Ω, qcWeight M ρ j C y z •
                condSiteState M ρ i (insert j C) (extendSite j C y z)) := by
    rw [icOneSidedBlock_condTwoSiteState_sub hM hρ hi hj hij hy r, havg,
      schattenNorm_one_real_smul, abs_of_nonneg (qcWeight_nonneg hM.1 hρ.posSemidef j C y r)]
  simp_rw [hterm]
  rw [← havg]
  simpa only [qcWeight] using sum_schattenNorm_one_sub_avg_le_sqrt_two_mul_holevo
    (fun r ↦ qcWeight_nonneg hM.1 hρ.posSemidef j C y r)
    (sum_qcWeight_eq_one hM.2 ρ hj hy)
    fun r ↦ condSiteState_isDensityMatrix hM.1 hρ i (insert j C) (extendSite j C y r)

/-- Outcome-averaged one-sided quantum-classical Pinsker inequality:
`∑ y, condProbC M ρ C y * ∑ r, ‖icOneSidedBlock M (...) r‖₁ ≤ √(2 * qcInfoGain M ρ i j C)`. -/
theorem sum_condProbC_mul_icOneSidedBlock_le_sqrt_qcInfoGain {M : Ω → Matrix S S ℂ}
    (hM : Matrix.IsPOVM M) {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix)
    (C : Finset V) {i j : V} (hij : i ≠ j) :
    ∑ y : C → Ω, condProbC M ρ C y *
        ∑ r : Ω, Matrix.schattenNorm 1
          (icOneSidedBlock M
            (condTwoSiteState M ρ i j hij C y -
              condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y) r) ≤
      Real.sqrt (2 * qcInfoGain M ρ i j C) := by
  let B : (C → Ω) → ℝ := fun y ↦
    ∑ r : Ω, Matrix.schattenNorm 1
      (icOneSidedBlock M
        (condTwoSiteState M ρ i j hij C y -
          condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y) r)
  by_cases hmem : i ∈ C ∨ j ∈ C
  · rw [qcInfoGain_eq_zero_of_mem M ρ hmem, mul_zero, Real.sqrt_zero]
    refine le_of_eq (Finset.sum_eq_zero fun y _ ↦ ?_)
    have h0 : condTwoSiteState M ρ i j hij C y -
        condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y = 0 :=
      condTwoSiteState_sub_kronecker_eq_zero hij
        (hmem.elim Or.inl fun hj ↦ Or.inr (Or.inl hj))
    have hB0 : B y = 0 := Finset.sum_eq_zero fun r _ ↦ by
      rw [h0, show icOneSidedBlock M 0 r = 0 by ext a b; simp [icOneSidedBlock_apply],
        Matrix.schattenNorm_zero zero_lt_one]
    change condProbC M ρ C y * B y = 0
    rw [hB0, mul_zero]
  · push Not at hmem
    rcases hmem with ⟨hi, hj⟩
    refine Real.le_sqrt_of_sq_le ?_
    have hcs : (∑ y : C → Ω, condProbC M ρ C y * B y) ^ 2 ≤
        ∑ y : C → Ω, condProbC M ρ C y * B y ^ 2 := by
      have hp_nn (y : C → Ω) : 0 ≤ condProbC M ρ C y := condProbC_nonneg hM.1 hρ.posSemidef C y
      simpa [← mul_assoc, mul_pow, Real.mul_self_sqrt (hp_nn _), Real.sq_sqrt (hp_nn _),
        sum_condProbC_eq_one hM.2 hρ C] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (C → Ω))
          (fun y ↦ Real.sqrt (condProbC M ρ C y))
          (fun y ↦ Real.sqrt (condProbC M ρ C y) * B y)
    refine hcs.trans ?_
    rw [← sum_qcHolevoFiber_eq_qcInfoGain M ρ hi hj hij, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hy : condProbC M ρ C y = 0
    · rw [hy, qcHolevoFiber_eq_zero_of_condProbC_eq_zero hM hρ.posSemidef hj hy,
        zero_mul, mul_zero]
    · have hpin := sum_schattenNorm_icOneSidedBlock_le_sqrt_holevo hM hρ hi hj hij hy
      have hfib_nn := qcHolevoFiber_nonneg hM hρ hi hj hij y
      have hhol_nn : 0 ≤ (condSiteState M ρ i C y).vonNeumannEntropy -
          ∑ r : Ω, qcWeight M ρ j C y r *
            (condSiteState M ρ i (insert j C) (extendSite j C y r)).vonNeumannEntropy := by
        rw [qcHolevoFiber_eq_mul_holevo i j hy] at hfib_nn
        have hp_pos : 0 < condProbC M ρ C y :=
          lt_of_le_of_ne (condProbC_nonneg hM.1 hρ.posSemidef C y) (Ne.symm hy)
        exact nonneg_of_mul_nonneg_right hfib_nn hp_pos
      have hB_nn : 0 ≤ B y := Finset.sum_nonneg fun r _ ↦ Matrix.schattenNorm_nonneg 1 _
      have hB_sq : B y ^ 2 ≤ 2 * ((condSiteState M ρ i C y).vonNeumannEntropy -
          ∑ r : Ω, qcWeight M ρ j C y r *
            (condSiteState M ρ i (insert j C) (extendSite j C y r)).vonNeumannEntropy) := by
        have hsq := pow_le_pow_left₀ hB_nn hpin 2
        simp only [qcWeight] at hhol_nn ⊢
        rwa [Real.sq_sqrt (mul_nonneg zero_le_two hhol_nn)] at hsq
      rw [qcHolevoFiber_eq_mul_holevo i j hy]
      nlinarith [mul_le_mul_of_nonneg_left hB_sq (condProbC_nonneg hM.1 hρ.posSemidef C y)]

private lemma distortion_const_nonneg_of_card_ge_two (hcard : 2 ≤ Fintype.card S)
    {M : Ω → Matrix S S ℂ} {K : ℝ}
    (hdist : ∀ ξ : Matrix (S × S) (S × S) ℂ, ξ.IsHermitian → ξ.partialTraceRight = 0 →
      Matrix.schattenNorm 1 ξ ≤ K * ∑ r : Ω, Matrix.schattenNorm 1 (icOneSidedBlock M ξ r)) :
    0 ≤ K := by
  obtain ⟨s₀, s₁, hs⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card S)
  let E₀ : Matrix S S ℂ := Matrix.of fun a b ↦ if a = s₀ ∧ b = s₀ then 1 else 0
  let E₁ : Matrix S S ℂ :=
    Matrix.of fun a b ↦ if a = s₀ ∧ b = s₀ then 1 else if a = s₁ ∧ b = s₁ then -1 else 0
  have hE₀H : E₀.IsHermitian := by
    ext a b; simp only [E₀, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases ha : a = s₀ <;> by_cases hb : b = s₀ <;> simp [ha, hb]
  have hE₁H : E₁.IsHermitian := by
    ext a b; simp only [E₁, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h1 : b = s₀ ∧ a = s₀
    · rcases h1 with ⟨rfl, rfl⟩; simp
    · by_cases h2 : b = s₁ ∧ a = s₁
      · rcases h2 with ⟨rfl, rfl⟩; simp [hs.symm]
      · have h1' : ¬(a = s₀ ∧ b = s₀) := fun h ↦ h1 ⟨h.2, h.1⟩
        have h2' : ¬(a = s₁ ∧ b = s₁) := fun h ↦ h2 ⟨h.2, h.1⟩
        simp [h1, h2, h1', h2']
  have htrE₁ : E₁.trace = 0 := by
    simp only [E₁, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, and_self]
    have hsplit : (∑ a : S, if a = s₀ then (1 : ℂ) else if a = s₁ then -1 else 0) =
        (∑ a : S, if a = s₀ then (1 : ℂ) else 0) +
          ∑ a : S, if a = s₁ then (-1 : ℂ) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha0 : a = s₀
      · subst ha0; simp [hs]
      · by_cases ha1 : a = s₁
        · subst ha1; simp [hs.symm]
        · simp [ha0, ha1]
    rw [hsplit]; simp
  let ξ : Matrix (S × S) (S × S) ℂ := E₀ ⊗ₖ E₁
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrFun h0 (s₀, s₀)) (s₀, s₀)
    simp [ξ, E₀, E₁, Matrix.kroneckerMap_apply] at hval
  have hξ_pos : 0 < Matrix.schattenNorm 1 ξ :=
    lt_of_le_of_ne (Matrix.schattenNorm_nonneg 1 ξ)
      (Ne.symm ((Matrix.schattenNorm_eq_zero_iff zero_lt_one).not.mpr hξ_ne))
  have hle := hdist ξ (Matrix.IsHermitian.kronecker hE₀H hE₁H)
    (by rw [Matrix.partialTraceRight_kronecker, htrE₁, zero_smul])
  have hsum_nn : 0 ≤ ∑ r : Ω, Matrix.schattenNorm 1 (icOneSidedBlock M ξ r) :=
    Finset.sum_nonneg fun r _ ↦ Matrix.schattenNorm_nonneg 1 _
  by_contra hK_neg
  push Not at hK_neg
  have hprod_le : K * ∑ r : Ω, Matrix.schattenNorm 1 (icOneSidedBlock M ξ r) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hK_neg.le hsum_nn
  linarith

/-- **One-sided quantum-classical correlation bound**: for any POVM `M` with one-sided distortion
constant `K` on right-partial-traceless Hermitian matrices, the `condProbC`-weighted average trace
norm of the two-site correlation operator is bounded by `K * √(2 * qcInfoGain M ρ i j C)`. -/
theorem sum_condProbC_mul_schattenNorm_sub_le_qcInfoGain {M : Ω → Matrix S S ℂ}
    (hM : Matrix.IsPOVM M)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) {K : ℝ}
    (hdist : ∀ ξ : Matrix (S × S) (S × S) ℂ, ξ.IsHermitian → ξ.partialTraceRight = 0 →
      Matrix.schattenNorm 1 ξ ≤ K * ∑ r : Ω, Matrix.schattenNorm 1 (icOneSidedBlock M ξ r))
    (C : Finset V) {i j : V} (hij : i ≠ j) :
    ∑ y : C → Ω, condProbC M ρ C y *
        Matrix.schattenNorm 1
          (condTwoSiteState M ρ i j hij C y -
            condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y) ≤
      K * Real.sqrt (2 * qcInfoGain M ρ i j C) := by
  have : Nonempty S := ⟨hρ.nonempty.some i⟩
  by_cases hcard : Fintype.card S ≤ 1
  · have hcard1 : Fintype.card S = 1 := le_antisymm hcard Fintype.card_pos
    have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hcard
    let s₀ : S := Classical.arbitrary S
    have hent0 (D : Matrix S S ℂ) (hD : D.IsDensityMatrix) : D.vonNeumannEntropy = 0 := by
      have hle := hD.vonNeumannEntropy_le_log_card
      rw [hcard1, Nat.cast_one, Real.log_one] at hle
      exact le_antisymm hle hD.vonNeumannEntropy_nonneg
    have hse0 (D_set : Finset V) : condSiteEntropy M ρ i D_set = 0 := by
      rw [condSiteEntropy_def]; split_ifs
      · rfl
      · exact Finset.sum_eq_zero fun y _ ↦ by
          rw [hent0 _ (condSiteState_isDensityMatrix hM.1 hρ i D_set y), mul_zero]
    have hqc0 : qcInfoGain M ρ i j C = 0 := by
      rw [qcInfoGain_def]; split_ifs <;> simp [hse0]
    have huniv : (Finset.univ : Finset (S × S)) = {(s₀, s₀)} := by
      ext ⟨x, y⟩; simp [Subsingleton.elim x s₀, Subsingleton.elim y s₀]
    have hmat_eq (A B : Matrix (S × S) (S × S) ℂ) (hA : A.IsDensityMatrix)
        (hB : B.IsDensityMatrix) : A = B := by
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      rw [Subsingleton.elim a₁ s₀, Subsingleton.elim a₂ s₀,
        Subsingleton.elim b₁ s₀, Subsingleton.elim b₂ s₀]
      have htrA : A (s₀, s₀) (s₀, s₀) = 1 := by
        simpa [Matrix.trace, huniv] using hA.trace
      have htrB : B (s₀, s₀) (s₀, s₀) = 1 := by
        simpa [Matrix.trace, huniv] using hB.trace
      rw [htrA, htrB]
    have hL0 : (∑ y : C → Ω, condProbC M ρ C y *
        Matrix.schattenNorm 1
          (condTwoSiteState M ρ i j hij C y -
            condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y)) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by
        have hdm1 := condTwoSiteState_isDensityMatrix hM.1 hρ i j hij C y
        have hdm2 : (condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y).IsDensityMatrix := by
          have hi_dm := condSiteState_isDensityMatrix hM.1 hρ i C y
          have hj_dm := condSiteState_isDensityMatrix hM.1 hρ j C y
          exact Matrix.isDensityMatrix_iff.mpr ⟨hi_dm.posSemidef.kronecker hj_dm.posSemidef,
            by rw [Matrix.trace_kronecker, hi_dm.trace, hj_dm.trace, mul_one]⟩
        rw [hmat_eq _ _ hdm1 hdm2, sub_self, Matrix.schattenNorm_zero zero_lt_one, mul_zero]
    rw [hL0, hqc0, mul_zero, Real.sqrt_zero, mul_zero]
  · have hK_nn : 0 ≤ K := distortion_const_nonneg_of_card_ge_two (by omega) hdist
    calc ∑ y : C → Ω, condProbC M ρ C y *
            Matrix.schattenNorm 1
              (condTwoSiteState M ρ i j hij C y -
                condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y)
        ≤ ∑ y : C → Ω, condProbC M ρ C y *
            (K * ∑ r : Ω, Matrix.schattenNorm 1
              (icOneSidedBlock M
                (condTwoSiteState M ρ i j hij C y -
                  condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y) r)) :=
          Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left
              (hdist _ (condTwoSiteState_sub_kronecker_isHermitian hM.1 hρ i j hij C y)
                (partialTraceRight_condTwoSiteState_sub_kronecker hM.1 hρ i j hij C y))
              (condProbC_nonneg hM.1 hρ.posSemidef C y)
      _ = K * ∑ y : C → Ω, condProbC M ρ C y *
            ∑ r : Ω, Matrix.schattenNorm 1
              (icOneSidedBlock M
                (condTwoSiteState M ρ i j hij C y -
                  condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y) r) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ K * Real.sqrt (2 * qcInfoGain M ρ i j C) :=
          mul_le_mul_of_nonneg_left
            (sum_condProbC_mul_icOneSidedBlock_le_sqrt_qcInfoGain hM hρ C hij) hK_nn

end OneSidedCorrelation

/-! ### 3. SWOR Telescoping Decoupling Inequality and Sharper Two-Site Boundary Bound -/

section DecouplingAndBoundary
variable {V S Ω : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Fintype Ω]

private def qcSnocEquiv (k : ℕ) : (Fin k → V) × V ≃ (Fin (k + 1) → V) where
  toFun p := Fin.snoc p.1 p.2
  invFun s := (Fin.init s, s (Fin.last k))
  left_inv p := Prod.ext (by ext r; simp [Fin.init]) (by simp)
  right_inv s := Fin.snoc_init_self s

/-- **One-sided quantum-classical SWOR decoupling inequality**: averaging `qcInfoGain` over tuple
sizes `0 ≤ k' < k` and `t ~ sworProb μ k'` (`1 ≤ k ≤ suppCard μ`) is bounded above by
`(1 / k) * ∑ i, π i * S(singleSiteRdm ρ i)`. -/
theorem qc_decoupling_expectation {k : ℕ} (hk : 1 ≤ k) {π μ : V → ℝ}
    (hπ_nn : ∀ i, 0 ≤ π i) (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1)
    (hk_supp : k ≤ suppCard μ) {M : Ω → Matrix S S ℂ} (hM : Matrix.IsPOVM M)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) :
    (1 / (k : ℝ)) * ∑ k' ∈ Finset.range k, ∑ t : Fin k' → V, sworProb μ k' t *
        ∑ a : V, ∑ b ∈ Finset.univ.erase a,
          π a * μ b * qcInfoGain M ρ a b (Finset.univ.image t) ≤
      (1 / (k : ℝ)) * ∑ i : V, π i * (singleSiteRdm ρ i).vonNeumannEntropy := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let pref : (Fin k → V) → ℕ → Finset V := fun j r ↦
    (Finset.univ.filter fun l : Fin k ↦ l.val < r).image j
  have hper_i (i : V) :
      ∑ k' ∈ Finset.range k, ∑ t : Fin k' → V, sworProb μ k' t *
          ∑ b ∈ Finset.univ.erase i, μ b * qcInfoGain M ρ i b (Finset.univ.image t) ≤
        (singleSiteRdm ρ i).vonNeumannEntropy := by
    let S_set : (Fin k → V) → ℕ → Finset V := fun j r ↦ (pref j r).erase i
    have hpt (j : Fin k → V) :
        (∑ k' ∈ Finset.range k, if h : k' < k then (if j ⟨k', h⟩ = i then 0 else
            qcInfoGain M ρ i (j ⟨k', h⟩) (pref j k')) else 0) ≤
          (singleSiteRdm ρ i).vonNeumannEntropy := by
      have htel :
          ∑ k' ∈ Finset.range k,
              (condSiteEntropy M ρ i (S_set j k') -
                condSiteEntropy M ρ i (S_set j (k' + 1))) ≤
            (singleSiteRdm ρ i).vonNeumannEntropy := by
        rw [Finset.sum_range_sub' (fun r ↦ condSiteEntropy M ρ i (S_set j r)) k,
          show S_set j 0 = ∅ by ext; simp [S_set, pref], condSiteEntropy_empty hρ i]
        linarith [condSiteEntropy_nonneg hM.1 hρ i (S_set j k)]
      refine (Finset.sum_le_sum fun k' hk' ↦ ?_).trans htel
      have hlt : k' < k := Finset.mem_range.mp hk'
      simp only [hlt, ↓reduceDIte]
      have hS_succ : S_set j (k' + 1) =
          if j ⟨k', hlt⟩ = i then S_set j k' else insert (j ⟨k', hlt⟩) (S_set j k') := by
        have hfilt : (Finset.univ.filter fun l : Fin k ↦ l.val < k' + 1) =
            insert ⟨k', hlt⟩ (Finset.univ.filter fun l : Fin k ↦ l.val < k') := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        dsimp only [S_set, pref]; rw [hfilt, Finset.image_insert]
        by_cases hji : j ⟨k', hlt⟩ = i
        · simp [hji, Finset.erase_insert_eq_erase]
        · simp [hji, Finset.erase_insert_of_ne hji]
      by_cases hji : j ⟨k', hlt⟩ = i
      · simp [hji, hS_succ]
      · simp only [hji, ↓reduceIte, hS_succ]
        have hiS : i ∉ S_set j k' := Finset.notMem_erase i _
        by_cases hiC : i ∈ pref j k'
        · rw [qcInfoGain_of_mem_left M ρ _ hiC]
          by_cases hjS : j ⟨k', hlt⟩ ∈ S_set j k'
          · rw [Finset.insert_eq_of_mem hjS, sub_self]
          · rw [← qcInfoGain_of_notMem M ρ hiS hjS]
            exact qcInfoGain_nonneg hM hρ i (j ⟨k', hlt⟩) (S_set j k')
        · rw [show S_set j k' = pref j k' from Finset.erase_eq_of_notMem hiC]
          by_cases hjC : j ⟨k', hlt⟩ ∈ pref j k'
          · rw [qcInfoGain_of_mem_right M ρ i hjC, Finset.insert_eq_of_mem hjC, sub_self]
          · rw [qcInfoGain_of_notMem M ρ hiC hjC]
    have havg :
        ∑ k' ∈ Finset.range k, ∑ j : Fin k → V, sworProb μ k j *
          (if h : k' < k then (if j ⟨k', h⟩ = i then 0 else
            qcInfoGain M ρ i (j ⟨k', h⟩) (pref j k')) else 0) ≤
          (singleSiteRdm ρ i).vonNeumannEntropy := by
      rw [Finset.sum_comm]
      calc _ = ∑ j : Fin k → V, sworProb μ k j * ∑ k' ∈ Finset.range k, _ :=
              Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ j : Fin k → V, sworProb μ k j * (singleSiteRdm ρ i).vonNeumannEntropy :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left (hpt j) (sworProb_nonneg hμ_nn hμ_sum k j)
        _ = _ := by
              rw [← Finset.sum_mul, sum_sworProb_eq_one hμ_nn hμ_sum hk_supp, one_mul]
    refine (Finset.sum_le_sum fun k' hk' ↦ ?_).trans havg
    have hlt : k' < k := Finset.mem_range.mp hk'
    let g : (Fin (k' + 1) → V) → ℝ := fun s ↦
      if s (Fin.last k') = i then 0
      else qcInfoGain M ρ i (s (Fin.last k')) (Finset.univ.image (Fin.init s))
    have hmarg :
        (∑ j : Fin k → V, sworProb μ k j *
            (if h : k' < k then (if j ⟨k', h⟩ = i then 0 else
              qcInfoGain M ρ i (j ⟨k', h⟩) (pref j k')) else 0)) =
          ∑ s : Fin (k' + 1) → V, sworProb μ (k' + 1) s * g s := by
      rw [← sum_sworProb_comp_castLE hμ_nn hμ_sum (Nat.succ_le_of_lt hlt) hk_supp g]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [hlt, ↓reduceDIte]; congr 1
      have himg : Finset.univ.image (Fin.init fun r : Fin (k' + 1) ↦
          j (Fin.castLE (Nat.succ_le_of_lt hlt) r)) = pref j k' := by
        ext v
        simp only [pref, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨r, hr⟩ ↦ ⟨⟨r.val, lt_trans r.isLt hlt⟩, r.isLt, hr⟩,
          fun ⟨l, hl, hlv⟩ ↦ ⟨⟨l.val, hl⟩, hlv⟩⟩
      simp only [g, himg]; rfl
    rw [hmarg, show ∑ s : Fin (k' + 1) → V, sworProb μ (k' + 1) s * g s =
        ∑ t : Fin k' → V, ∑ b : V, sworProb μ (k' + 1) (Fin.snoc t b) *
          (if b = i then 0 else qcInfoGain M ρ i b (Finset.univ.image t)) by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (qcSnocEquiv k') _ _ fun ⟨t, b⟩ ↦ by
        simp [qcSnocEquiv, g, Fin.init_snoc, Fin.snoc_last]).symm]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [Finset.mul_sum, show (∑ b : V, sworProb μ (k' + 1) (Fin.snoc t b) *
        (if b = i then 0 else qcInfoGain M ρ i b (Finset.univ.image t))) =
        ∑ b ∈ Finset.univ.erase i, sworProb μ (k' + 1) (Fin.snoc t b) *
          qcInfoGain M ρ i b (Finset.univ.image t) by
      rw [show Finset.univ.erase i = Finset.univ.filter (fun b : V ↦ b ≠ i) by ext; simp,
        Finset.sum_filter]
      exact Finset.sum_congr rfl fun b _ ↦ by by_cases h : b = i <;> simp [h]]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    rw [← mul_assoc]
    by_cases hb : b ∈ Set.range t
    · rw [qcInfoGain_of_mem_right M ρ i (by simpa [Set.mem_range] using hb), mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right
        (sworProb_snoc_ge_mul hμ_nn hμ_sum (lt_of_lt_of_le hlt hk_supp) hb)
        (qcInfoGain_nonneg hM hρ i b _)
  calc _ = ∑ i : V, π i * ∑ k' ∈ Finset.range k, ∑ t : Fin k' → V, sworProb μ k' t *
            ∑ b ∈ Finset.univ.erase i, μ b * qcInfoGain M ρ i b (Finset.univ.image t) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hper_i i) (hπ_nn i)

/-- Dimension-logarithm upper bound for `qc_decoupling_expectation`:
`(1 / k) * ... ≤ (∑ i, π i) * log |S| / k`. -/
theorem qc_decoupling_expectation_le_log {k : ℕ} (hk : 1 ≤ k) {π μ : V → ℝ}
    (hπ_nn : ∀ i, 0 ≤ π i) (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1)
    (hk_supp : k ≤ suppCard μ) {M : Ω → Matrix S S ℂ} (hM : Matrix.IsPOVM M)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) :
    (1 / (k : ℝ)) * ∑ k' ∈ Finset.range k, ∑ t : Fin k' → V, sworProb μ k' t *
        ∑ a : V, ∑ b ∈ Finset.univ.erase a,
          π a * μ b * qcInfoGain M ρ a b (Finset.univ.image t) ≤
      (∑ i : V, π i) * Real.log (Fintype.card S) / (k : ℝ) := by
  refine (qc_decoupling_expectation hk hπ_nn hμ_nn hμ_sum hk_supp hM hρ).trans ?_
  rw [one_div, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left
      (singleSiteRdm_isDensityMatrix hρ i).vonNeumannEntropy_le_log_card (hπ_nn i)

/-- Sharper indicator boundary bound for two-site marginals of `sepApproxState M ρ C`: replaces
`(if i ∈ C then 2 else 0) + (if j ∈ C then 2 else 0)` by the single `2`-penalty
`if i ∈ C ∨ j ∈ C then 2 else 0`. -/
theorem schattenNorm_one_twoSiteRdm_sub_sepApproxState_le_indicator
    {M : Ω → Matrix S S ℂ} (hM : Matrix.IsPOVM M) {ρ : Matrix (V → S) (V → S) ℂ}
    (hρ : ρ.IsDensityMatrix) (C : Finset V) {i j : V} (hij : i ≠ j) :
    Matrix.schattenNorm 1 (twoSiteRdm ρ i j hij - twoSiteRdm (sepApproxState M ρ C) i j hij) ≤
      (if i ∈ C ∨ j ∈ C then (2 : ℝ) else 0) +
        ∑ y : C → Ω, condProbC M ρ C y *
          Matrix.schattenNorm 1
            (condTwoSiteState M ρ i j hij C y -
              condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y) := by
  by_cases hmem : i ∈ C ∨ j ∈ C
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hmem hn)]
    have hle2 : Matrix.schattenNorm 1
        (twoSiteRdm ρ i j hij - twoSiteRdm (sepApproxState M ρ C) i j hij) ≤ 2 :=
      schattenNorm_one_sub_le_two_of_isDensityMatrix (twoSiteRdm_isDensityMatrix hρ i j hij)
        (twoSiteRdm_isDensityMatrix (sepApproxState_isDensityMatrix hM hρ C) i j hij)
    have hsum_nn : 0 ≤ ∑ y : C → Ω, condProbC M ρ C y *
        Matrix.schattenNorm 1
          (condTwoSiteState M ρ i j hij C y -
            condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y) :=
      Finset.sum_nonneg fun y _ ↦ mul_nonneg (condProbC_nonneg hM.1 hρ.posSemidef C y)
        (Matrix.schattenNorm_nonneg 1 _)
    linarith
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem), zero_add]
    push Not at hmem
    exact schattenNorm_one_twoSiteRdm_sub_sepApproxState_le_of_notMem hM hρ hmem.1 hmem.2 hij

/-- Combined two-site approximation bound for `sepApproxState M ρ C` in terms of the boundary
indicator and `K * √(2 * qcInfoGain M ρ i j C)`. -/
theorem schattenNorm_one_twoSiteRdm_sub_sepApproxState_le_qcInfoGain
    {M : Ω → Matrix S S ℂ} (hM : Matrix.IsPOVM M) {ρ : Matrix (V → S) (V → S) ℂ}
    (hρ : ρ.IsDensityMatrix) {K : ℝ}
    (hdist : ∀ ξ : Matrix (S × S) (S × S) ℂ, ξ.IsHermitian → ξ.partialTraceRight = 0 →
      Matrix.schattenNorm 1 ξ ≤ K * ∑ r : Ω, Matrix.schattenNorm 1 (icOneSidedBlock M ξ r))
    (C : Finset V) {i j : V} (hij : i ≠ j) :
    Matrix.schattenNorm 1 (twoSiteRdm ρ i j hij - twoSiteRdm (sepApproxState M ρ C) i j hij) ≤
      (if i ∈ C ∨ j ∈ C then (2 : ℝ) else 0) + K * Real.sqrt (2 * qcInfoGain M ρ i j C) := by
  linarith [schattenNorm_one_twoSiteRdm_sub_sepApproxState_le_indicator hM hρ C hij,
    sum_condProbC_mul_schattenNorm_sub_le_qcInfoGain hM hρ hdist C hij]

end DecouplingAndBoundary

end Papers.arxiv_2410_08322
