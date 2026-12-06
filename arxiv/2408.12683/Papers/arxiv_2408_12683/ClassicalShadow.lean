module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Wojciech Szpankowski, "New
   Bounds on Quantum Sample Complexity of Measurement Classes", arXiv:2408.12683 (v1),
   https://arxiv.org/abs/2408.12683v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.InformationTheory.UnitaryDesign.ClassicalShadow
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2408_12683.LearningModel
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Classical Shadow Estimation, Unbiasedness, Shadow Norm & 3-Design Bounds

Classical-shadow measurement channel, tomographic completeness, linear inversion, single-copy
shadow observables, unbiasedness of classical shadows and empirical shadow risk, shadow norm, and
unitary `3`-design Hilbert–Schmidt bounds in `arXiv:2408.12683v1`, under standard Lean axioms.

## Main declarations

- `shadowChannel`, `IsTomographicallyComplete`, `shadowChannelEquiv`, `shadowChannelInv`,
  `isTomographicallyComplete_of_isUnitaryDesign_two`, `shadowChannelInv_eq_twoDesignShadowInverse`:
  shadow channel `Γ_S`, completeness, linear inverse `Γ_S⁻¹`, and `2`-design inversion identity.
- `ShadowOutcome`, `shadowSampleObservable`, `classicalShadow`, `shadowOutcomeMeasure`,
  `sum_bornProb_smul_classicalShadow`, `integral_classicalShadow_eq`,
  `integral_re_trace_classicalShadow`: shadow POVM, `ρ̂`, outcome measure, and unbiasedness.
- `singleShadowLoss`, `shadowEmpiricalLoss`, `jointShadowSampleMeasure`,
  `integral_pi_jointShadowSampleMeasure`, `shadowEmpiricalLoss_unbiased`: single-shadow and
  empirical shadow losses, joint sample-outcome law, `n`-fold expectation bridge, and unbiasedness.
- `tracelessPart`, `shadowNormSq`, `shadowNorm`,
  `shadowNormSq_le_three_trace_sq_of_isUnitaryDesign_three`,
  `shadowNorm_le_sqrt_three_trace_sq_of_isUnitaryDesign_three`: traceless projection, shadow norm,
  and unitary `3`-design Hilbert–Schmidt bounds.

## Source correspondence

- Section III.A (`arXiv:2408.12683v1`, `main.tex:275–339`):
  `shadowChannel`, `IsTomographicallyComplete`, `shadowChannelInv`, `ShadowOutcome`,
  `shadowSampleObservable`, `classicalShadow`, Fact 2 (`sum_bornProb_smul_classicalShadow`,
  `integral_classicalShadow_eq`), `singleShadowLoss`, `shadowEmpiricalLoss`, Remark 1
  (`shadowEmpiricalLoss_unbiased`).
- Section III.B (`arXiv:2408.12683v1`,
  `main.tex:341–356`): Definition 2 (`shadowNormSq`, `shadowNorm`) and `3`-design bound
  (`shadowNorm_le_sqrt_three_trace_sq_of_isUnitaryDesign_three`).

## Formalization Notes

1. `main.tex:290` states `Γ` is invertible merely by linearity; invertibility requires tomographic
   completeness (`IsTomographicallyComplete S`, cf. Fact 2 at `main.tex:305`).
2. Definition 2 (`main.tex:349`) omits `𝔼_{U ∈ S}` and writes `⟨j| U Γ⁻¹[O] U† |j⟩²` instead of
   `𝔼_{U ∈ S} ∑_j ⟨j| U† σ U |j⟩ (Re ⟨j| U† Γ⁻¹[O] U |j⟩)²`; `shadowNormSq` uses
   `Matrix.empiricalShadowThirdMoment`, matching `[Huang2020, Lemma 1]` and Eq. (5)
   (`main.tex:354`).
3. Section III.A (`main.tex:275, 286`) is specialized to uniform sampling over a finite unitary
   `Finset S`, covering all Clifford 2- and 3-designs and Pauli ensembles used in the paper.
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory
open MeasureTheory ProbabilityTheory QuantumInformation

namespace Papers.arxiv_2408_12683

section Helpers

private lemma continuous_ofMatrix {m n : Type*} [Finite m] [Finite n] :
    Continuous (CStarMatrix.ofMatrix : Matrix m n ℂ → CStarMatrix m n ℂ) := by
  cases nonempty_fintype m; cases nonempty_fintype n
  rw [CStarMatrix.ofMatrix_eq_ofMatrixL (m := m) (n := n) (A := ℂ)]
  exact CStarMatrix.ofMatrixL.continuous

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) : (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma trace_mul_single_diag {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℂ) (j : d) : (M * Matrix.single j j (1 : ℂ)).trace = M j j := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hij.symm])
    (fun hj ↦ False.elim (hj (Finset.mem_univ j))), Finset.sum_eq_single j
    (fun k _ hkj ↦ by simp [hkj.symm]) (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
  simp

private lemma posSemidef_conj_single_diag {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix d d ℂ) (j : d) : (U * Matrix.single j j (1 : ℂ) * Uᴴ).PosSemidef := by
  have hsq : Matrix.single j j (1 : ℂ) * Matrix.single j j (1 : ℂ) =
      Matrix.single j j (1 : ℂ) := by rw [Matrix.single_mul_single_same, mul_one]
  have hfac : U * Matrix.single j j (1 : ℂ) * Uᴴ =
      (Matrix.single j j (1 : ℂ) * Uᴴ)ᴴ * (Matrix.single j j (1 : ℂ) * Uᴴ) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_single,
      star_one, ← Matrix.mul_assoc, Matrix.mul_assoc U (Matrix.single j j 1) (Matrix.single j j 1),
      hsq]
  rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma isUnitaryDesign_two_of_three_any {d : Type*} [Fintype d] [DecidableEq d]
    {S : Finset (Matrix d d ℂ)} (h3 : Matrix.IsUnitaryDesign 3 S) :
    Matrix.IsUnitaryDesign 2 S := by
  by_cases hd : Nonempty d
  · exact h3.two_of_three
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have : IsEmpty (Fin 2 → d) := ⟨fun f ↦ IsEmpty.false (f 0)⟩
    rcases (Matrix.isUnitaryDesign_def 3 S).mp h3 with ⟨hne, hU, -⟩
    exact (Matrix.isUnitaryDesign_def 2 S).mpr ⟨hne, hU, fun _ ↦ Subsingleton.elim _ _⟩

private lemma isDensityMatrix_single_diag {d : Type*} [Fintype d] [DecidableEq d] (i₀ : d) :
    (Matrix.single i₀ i₀ (1 : ℂ)).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨by simpa using posSemidef_conj_single_diag (1 : Matrix d d ℂ) i₀, by simp [Matrix.trace]⟩

private lemma isDensityMatrix_conj_unitary {d : Type*} [Fintype d] [DecidableEq d]
    {σ V : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) (hV : V ∈ Matrix.unitaryGroup d ℂ) :
    (Vᴴ * σ * V).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨by simpa [Matrix.mul_assoc] using hσ.posSemidef.conjTranspose_mul_mul_same V, ?_⟩
  have hunit : V * Vᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hV
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hunit, Matrix.one_mul, hσ.trace]

end Helpers

/-! ### 1. Shadow Channel, Tomographic Completeness & Linear Inversion -/

section ShadowChannel
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Empirical classical-shadow channel `Γ_S` averaging `∑_j ⟨j| U† O U |j⟩ U |j⟩⟨j| U†` over `S`. -/
def shadowChannel (S : Finset (Matrix d d ℂ)) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun := Matrix.empiricalShadowChannel S
  map_add' := Matrix.empiricalShadowChannel_add S
  map_smul' := Matrix.empiricalShadowChannel_smul S
/-- Definitional function equality for `shadowChannel S`. -/
theorem shadowChannel_def (S : Finset (Matrix d d ℂ)) :
    ⇑(shadowChannel S) = Matrix.empiricalShadowChannel S := by rfl
/-- Evaluation of `shadowChannel S` at `O` equals `Matrix.empiricalShadowChannel S O`. -/
@[simp, grind =] theorem shadowChannel_apply (S : Finset (Matrix d d ℂ)) (O : Matrix d d ℂ) :
    shadowChannel S O = Matrix.empiricalShadowChannel S O := by rfl

/-- A finite ensemble `S` is tomographically complete if `S` is nonempty, consists of unitaries,
and `shadowChannel S` is injective. -/
def IsTomographicallyComplete (S : Finset (Matrix d d ℂ)) : Prop :=
  S.Nonempty ∧ (∀ U ∈ S, U ∈ Matrix.unitaryGroup d ℂ) ∧ Function.Injective (shadowChannel S)
/-- Definitional equality for `IsTomographicallyComplete S`. -/
theorem isTomographicallyComplete_def (S : Finset (Matrix d d ℂ)) :
    IsTomographicallyComplete S = (S.Nonempty ∧ (∀ U ∈ S, U ∈ Matrix.unitaryGroup d ℂ) ∧
      Function.Injective (shadowChannel S)) := by rfl
/-- Characterization of `IsTomographicallyComplete S`. -/
@[simp, grind =] theorem isTomographicallyComplete_iff {S : Finset (Matrix d d ℂ)} :
    IsTomographicallyComplete S ↔ S.Nonempty ∧ (∀ U ∈ S, U ∈ Matrix.unitaryGroup d ℂ) ∧
      Function.Injective (shadowChannel S) := by rfl
/-- Nonemptiness of a tomographically complete unitary ensemble. -/
theorem IsTomographicallyComplete.nonempty {S : Finset (Matrix d d ℂ)}
    (hS : IsTomographicallyComplete S) : S.Nonempty := hS.1
/-- Unitarity of every matrix in a tomographically complete ensemble. -/
theorem IsTomographicallyComplete.unitary {S : Finset (Matrix d d ℂ)}
    (hS : IsTomographicallyComplete S) : ∀ U ∈ S, U ∈ Matrix.unitaryGroup d ℂ := hS.2.1
/-- Injectivity of `shadowChannel S` for a tomographically complete ensemble. -/
theorem IsTomographicallyComplete.injective {S : Finset (Matrix d d ℂ)}
    (hS : IsTomographicallyComplete S) : Function.Injective (shadowChannel S) := hS.2.2

/-- Linear equivalence induced by `shadowChannel S` on `Matrix d d ℂ`. -/
def shadowChannelEquiv (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) : Matrix d d ℂ ≃ₗ[ℂ] Matrix d d ℂ :=
  LinearEquiv.ofBijective (shadowChannel S)
    ⟨hS.injective, LinearMap.injective_iff_surjective.mp hS.injective⟩
/-- Definitional equation for `shadowChannelEquiv S hS`. -/
theorem shadowChannelEquiv_def (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S) :
    shadowChannelEquiv S hS = LinearEquiv.ofBijective (shadowChannel S)
      ⟨hS.injective, LinearMap.injective_iff_surjective.mp hS.injective⟩ := by rfl
/-- Evaluation of `shadowChannelEquiv S hS` agrees with `shadowChannel S`. -/
@[simp, grind =] theorem shadowChannelEquiv_apply (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (O : Matrix d d ℂ) :
    shadowChannelEquiv S hS O = shadowChannel S O := by rfl

/-- Inverse linear map `Γ_S⁻¹` of `shadowChannel S`. -/
def shadowChannelInv (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  (shadowChannelEquiv S hS).symm.toLinearMap
/-- Definitional equation for `shadowChannelInv S hS`. -/
theorem shadowChannelInv_def (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S) :
    shadowChannelInv S hS = (shadowChannelEquiv S hS).symm.toLinearMap := by rfl
/-- Evaluation of `shadowChannelInv S hS` agrees with `(shadowChannelEquiv S hS).symm`. -/
@[simp, grind =] theorem shadowChannelInv_apply (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (O : Matrix d d ℂ) :
    shadowChannelInv S hS O = (shadowChannelEquiv S hS).symm O := by rfl
/-- Right-inverse identity `shadowChannel S (shadowChannelInv S hS O) = O`. -/
theorem shadowChannel_shadowChannelInv (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (O : Matrix d d ℂ) :
    shadowChannel S (shadowChannelInv S hS O) = O := (shadowChannelEquiv S hS).apply_symm_apply O
/-- Left-inverse identity `shadowChannelInv S hS (shadowChannel S O) = O`. -/
theorem shadowChannelInv_shadowChannel (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (O : Matrix d d ℂ) :
    shadowChannelInv S hS (shadowChannel S O) = O := (shadowChannelEquiv S hS).symm_apply_apply O
/-- `shadowChannelInv S hS` commutes with conjugate transposition. -/
theorem shadowChannelInv_conjTranspose (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (O : Matrix d d ℂ) :
    (shadowChannelInv S hS O)ᴴ = shadowChannelInv S hS Oᴴ := by
  apply hS.injective; rw [shadowChannel_shadowChannelInv, shadowChannel_apply,
    ← Matrix.empiricalShadowChannel_conjTranspose, ← shadowChannel_apply,
    shadowChannel_shadowChannelInv]
/-- `shadowChannelInv S hS` preserves Hermiticity. -/
theorem isHermitian_shadowChannelInv (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) {O : Matrix d d ℂ} (hO : O.IsHermitian) :
    (shadowChannelInv S hS O).IsHermitian := by
  rw [Matrix.IsHermitian, shadowChannelInv_conjTranspose, hO.eq]
/-- `shadowChannelInv S hS` fixes the identity matrix `1`. -/
theorem shadowChannelInv_one (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) : shadowChannelInv S hS 1 = 1 := by
  apply hS.injective; rw [shadowChannel_shadowChannelInv, shadowChannel_apply,
    Matrix.empiricalShadowChannel_one_of_unitary hS.nonempty hS.unitary]
/-- `shadowChannelInv S hS` preserves matrix trace. -/
theorem trace_shadowChannelInv (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (O : Matrix d d ℂ) :
    (shadowChannelInv S hS O).trace = O.trace := by
  conv_rhs => rw [← shadowChannel_shadowChannelInv S hS O]
  rw [shadowChannel_apply, Matrix.trace_empiricalShadowChannel_of_unitary hS.nonempty hS.unitary]
/-- Self-adjointness of `shadowChannelInv S hS` under the bilinear trace pairing. -/
theorem trace_mul_shadowChannelInv (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (A B : Matrix d d ℂ) :
    (A * shadowChannelInv S hS B).trace = (shadowChannelInv S hS A * B).trace := by
  conv_lhs => rw [← shadowChannel_shadowChannelInv S hS A]
  rw [shadowChannel_apply, ← Matrix.trace_mul_empiricalShadowChannel, ← shadowChannel_apply,
    shadowChannel_shadowChannelInv]
/-- Every unitary `2`-design is tomographically complete. -/
theorem isTomographicallyComplete_of_isUnitaryDesign_two {S : Finset (Matrix d d ℂ)}
    (hS : Matrix.IsUnitaryDesign 2 S) : IsTomographicallyComplete S := by
  rcases (Matrix.isUnitaryDesign_def 2 S).mp hS with ⟨hne, hU, -⟩
  refine ⟨hne, hU, fun O₁ O₂ hEq ↦ ?_⟩
  simpa [shadowChannel_apply, Matrix.twoDesignShadowInverse_empiricalShadowChannel hS] using
    congrArg (Matrix.twoDesignShadowInverse (d := d)) hEq
/-- Every unitary `3`-design is tomographically complete. -/
theorem isTomographicallyComplete_of_isUnitaryDesign_three {S : Finset (Matrix d d ℂ)}
    (h3 : Matrix.IsUnitaryDesign 3 S) : IsTomographicallyComplete S :=
  isTomographicallyComplete_of_isUnitaryDesign_two (isUnitaryDesign_two_of_three_any h3)
/-- For any unitary `2`-design `S`, `shadowChannelInv` equals `Matrix.twoDesignShadowInverse`. -/
theorem shadowChannelInv_eq_twoDesignShadowInverse {S : Finset (Matrix d d ℂ)}
    (hS : Matrix.IsUnitaryDesign 2 S) (O : Matrix d d ℂ) :
    shadowChannelInv S (isTomographicallyComplete_of_isUnitaryDesign_two hS) O =
      Matrix.twoDesignShadowInverse O := by
  apply (isTomographicallyComplete_of_isUnitaryDesign_two hS).injective
  rw [shadowChannel_shadowChannelInv, shadowChannel_apply,
    Matrix.empiricalShadowChannel_twoDesignShadowInverse hS]

end ShadowChannel

/-! ### 2. Shadow Outcome, Sample Observable, Classical Shadow & Unbiasedness -/

section ClassicalShadowUnbiased

/-- Classical outcome `(U, j)` of a single-copy randomized unitary-basis measurement from `S`. -/
structure ShadowOutcome (d : Type*) (S : Finset (Matrix d d ℂ)) where
  /-- Unitary matrix `U ∈ S` sampled in the measurement round. -/
  unitary : ↥S
  /-- Computational-basis index `j : d` observed after rotating by `U`. -/
  basisIdx : d

/-- Extensionality lemma for `ShadowOutcome d S`. -/
@[ext] theorem ShadowOutcome.ext {d : Type*} {S : Finset (Matrix d d ℂ)}
    {ω₁ ω₂ : ShadowOutcome d S} (hU : ω₁.unitary = ω₂.unitary)
    (hj : ω₁.basisIdx = ω₂.basisIdx) : ω₁ = ω₂ := by cases ω₁; cases ω₂; cases hU; cases hj; rfl
/-- Equivalence between `ShadowOutcome d S` and `↥S × d`. -/
def ShadowOutcome.equivProd (d : Type*) (S : Finset (Matrix d d ℂ)) :
    ShadowOutcome d S ≃ ↥S × d where
  toFun ω := (ω.unitary, ω.basisIdx); invFun p := ⟨p.1, p.2⟩
  left_inv ω := by cases ω; rfl
  right_inv p := by cases p; rfl
/-- Forward application of `ShadowOutcome.equivProd`. -/
@[simp] theorem ShadowOutcome.equivProd_apply {d : Type*} (S : Finset (Matrix d d ℂ))
    (ω : ShadowOutcome d S) : ShadowOutcome.equivProd d S ω = (ω.unitary, ω.basisIdx) := by rfl
/-- Inverse application of `ShadowOutcome.equivProd`. -/
@[simp] theorem ShadowOutcome.equivProd_symm_apply {d : Type*} (S : Finset (Matrix d d ℂ))
    (p : ↥S × d) : (ShadowOutcome.equivProd d S).symm p = ⟨p.1, p.2⟩ := by rfl
/-- Finite-type instance on `ShadowOutcome d S`. -/
instance instFintypeShadowOutcome {d : Type*} [Fintype d] (S : Finset (Matrix d d ℂ)) :
    Fintype (ShadowOutcome d S) := Fintype.ofEquiv (↥S × d) (ShadowOutcome.equivProd d S).symm
/-- Discrete measurable space on `ShadowOutcome d S`. -/
instance instMeasurableSpaceShadowOutcome (d : Type*) (S : Finset (Matrix d d ℂ)) :
    MeasurableSpace (ShadowOutcome d S) := ⊤
/-- Discrete measurable-space witness on `ShadowOutcome d S`. -/
instance instDiscreteMeasurableSpaceShadowOutcome (d : Type*) (S : Finset (Matrix d d ℂ)) :
    DiscreteMeasurableSpace (ShadowOutcome d S) := ⟨fun _ ↦ trivial⟩
/-- Cardinality of `ShadowOutcome d S` equals `S.card * Fintype.card d`. -/
@[simp] theorem card_shadowOutcome {d : Type*} [Fintype d] (S : Finset (Matrix d d ℂ)) :
    Fintype.card (ShadowOutcome d S) = S.card * Fintype.card d := by
  rw [Fintype.card_congr (ShadowOutcome.equivProd d S), Fintype.card_prod, Fintype.card_coe]
/-- Sum over `ShadowOutcome d S` equals the nested sum over `V ∈ S` and `j : d`. -/
theorem sum_shadowOutcome {β : Type*} [AddCommMonoid β] {d : Type*} [Fintype d]
    (S : Finset (Matrix d d ℂ)) (f : Matrix d d ℂ → d → β) :
    (∑ ω : ShadowOutcome d S, f ω.unitary.1 ω.basisIdx) = ∑ V ∈ S, ∑ j : d, f V j := by
  rw [← Equiv.sum_comp (ShadowOutcome.equivProd d S).symm, Fintype.sum_prod_type]
  simp only [ShadowOutcome.equivProd_symm_apply]; rw [← Finset.sum_attach S]; rfl

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Single-copy POVM realizing uniform random selection of `U ∈ S` followed by basis measurement
`U |j⟩⟨j| U†`. -/
def shadowSampleObservable (S : Finset (Matrix d d ℂ)) (hne : S.Nonempty)
    (hU : ∀ U ∈ S, U ∈ Matrix.unitaryGroup d ℂ) : QuantumObservable d (ShadowOutcome d S) :=
  QuantumObservable.mk
    (fun ω ↦ CStarMatrix.ofMatrix
      ((S.card : ℂ)⁻¹ • (ω.unitary.1 * Matrix.single ω.basisIdx ω.basisIdx 1 * ω.unitary.1ᴴ)))
    (fun ω ↦ by
      rw [CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]
      have hreal : ((S.card : ℂ)⁻¹ : ℂ) •
          (ω.unitary.1 * Matrix.single ω.basisIdx ω.basisIdx 1 * ω.unitary.1ᴴ) = (S.card : ℝ)⁻¹ •
            (ω.unitary.1 * Matrix.single ω.basisIdx ω.basisIdx 1 * ω.unitary.1ᴴ) := by
        ext a b; simp [Complex.real_smul]
      rw [hreal]; exact (posSemidef_conj_single_diag ω.unitary.1 ω.basisIdx).smul (by positivity))
    (by
      change (∑ ω : ShadowOutcome d S, CStarMatrix.ofMatrixₗ (R := ℂ)
          ((S.card : ℂ)⁻¹ • (ω.unitary.1 * Matrix.single ω.basisIdx ω.basisIdx 1 *
            ω.unitary.1ᴴ))) = CStarMatrix.ofMatrix (1 : Matrix d d ℂ)
      rw [← map_sum]; refine congrArg CStarMatrix.ofMatrix ?_
      change (∑ ω : ShadowOutcome d S, (S.card : ℂ)⁻¹ •
        (ω.unitary.1 * Matrix.single ω.basisIdx ω.basisIdx 1 * ω.unitary.1ᴴ)) = 1
      rw [sum_shadowOutcome S (fun V j ↦ (S.card : ℂ)⁻¹ • (V * Matrix.single j j (1 : ℂ) * Vᴴ))]
      have hsum1 : (∑ j : d, Matrix.single j j (1 : ℂ)) = 1 := by
        ext a b; simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab, show ∀ j : d, ¬ (j = a ∧ j = b) from fun j ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)]
      simp_rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hsum1, Matrix.mul_one]
      have hunit : ∀ V ∈ S, V * Vᴴ = 1 := fun V hV ↦ by
        simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem (hU V hV)
      rw [Finset.sum_congr rfl hunit, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
        inv_smul_smul₀ (Nat.cast_ne_zero.mpr hne.card_ne_zero)])
/-- Definitional function equality for `shadowSampleObservable S hne hU`. -/
theorem shadowSampleObservable_def (S : Finset (Matrix d d ℂ)) (hne : S.Nonempty)
    (hU : ∀ U ∈ S, U ∈ Matrix.unitaryGroup d ℂ) :
    ⇑(shadowSampleObservable S hne hU) = fun ω : ShadowOutcome d S ↦ CStarMatrix.ofMatrix
      ((S.card : ℂ)⁻¹ • (ω.unitary.1 * Matrix.single ω.basisIdx ω.basisIdx 1 * ω.unitary.1ᴴ)) := by
  rfl
/-- Evaluation of `shadowSampleObservable S hne hU` at outcome `ω`. -/
@[simp, grind =] theorem shadowSampleObservable_apply (S : Finset (Matrix d d ℂ))
    (hne : S.Nonempty) (hU : ∀ U ∈ S, U ∈ Matrix.unitaryGroup d ℂ) (ω : ShadowOutcome d S) :
    shadowSampleObservable S hne hU ω = CStarMatrix.ofMatrix
      ((S.card : ℂ)⁻¹ • (ω.unitary.1 * Matrix.single ω.basisIdx ω.basisIdx 1 * ω.unitary.1ᴴ)) := by
  rfl
/-- Born outcome probability `(1 / |S|) Re ⟨j| U† ρ U |j⟩` of `shadowSampleObservable` on `ρ`. -/
theorem bornProb_shadowSampleObservable (S : Finset (Matrix d d ℂ)) (hne : S.Nonempty)
    (hU : ∀ U ∈ S, U ∈ Matrix.unitaryGroup d ℂ) (ρ : Matrix d d ℂ) (ω : ShadowOutcome d S) :
    bornProb (shadowSampleObservable S hne hU) (CStarMatrix.ofMatrix ρ) ω =
      (S.card : ℝ)⁻¹ * ((ω.unitary.1ᴴ * ρ * ω.unitary.1) ω.basisIdx ω.basisIdx).re := by
  rw [bornProb_ofMatrix, shadowSampleObservable_apply, Equiv.symm_apply_apply, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul]; congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, trace_mul_single_diag]

/-- Classical shadow matrix `ρ̂ = Γ_S⁻¹(U |j⟩⟨j| U†)` reconstructed from outcome `ω = (U, j)`. -/
def classicalShadow (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (ω : ShadowOutcome d S) : Matrix d d ℂ :=
  shadowChannelInv S hS (ω.unitary.1 * Matrix.single ω.basisIdx ω.basisIdx 1 * ω.unitary.1ᴴ)
/-- Definitional function equality for `classicalShadow S hS`. -/
theorem classicalShadow_def (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S) :
    classicalShadow S hS = fun ω : ShadowOutcome d S ↦ shadowChannelInv S hS
      (ω.unitary.1 * Matrix.single ω.basisIdx ω.basisIdx 1 * ω.unitary.1ᴴ) := by rfl
/-- Evaluation of `classicalShadow S hS` at outcome `ω`. -/
@[simp, grind =] theorem classicalShadow_apply (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (ω : ShadowOutcome d S) :
    classicalShadow S hS ω = shadowChannelInv S hS
      (ω.unitary.1 * Matrix.single ω.basisIdx ω.basisIdx 1 * ω.unitary.1ᴴ) := by rfl
/-- Every classical shadow `classicalShadow S hS ω` is Hermitian. -/
theorem isHermitian_classicalShadow (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (ω : ShadowOutcome d S) :
    (classicalShadow S hS ω).IsHermitian :=
  isHermitian_shadowChannelInv S hS (posSemidef_conj_single_diag ω.unitary.1 ω.basisIdx).isHermitian
/-- Every classical shadow `classicalShadow S hS ω` has unit trace. -/
theorem trace_classicalShadow (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (ω : ShadowOutcome d S) :
    (classicalShadow S hS ω).trace = 1 := by
  have hunit : ω.unitary.1ᴴ * ω.unitary.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem (hS.unitary ω.unitary.1 ω.unitary.2)
  rw [classicalShadow_apply, trace_shadowChannelInv, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    hunit, Matrix.one_mul, ← Matrix.one_mul (Matrix.single ω.basisIdx ω.basisIdx (1 : ℂ)),
    trace_mul_single_diag]; simp
/-- Complex trace pairing `tr(O ρ̂)` equals `⟨j| U† Γ_S⁻¹(O) U |j⟩`. -/
theorem trace_mul_classicalShadow (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (O : Matrix d d ℂ) (ω : ShadowOutcome d S) :
    (O * classicalShadow S hS ω).trace =
      (ω.unitary.1ᴴ * shadowChannelInv S hS O * ω.unitary.1) ω.basisIdx ω.basisIdx := by
  rw [classicalShadow_apply, trace_mul_shadowChannelInv, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_single_diag]
/-- Real trace pairing `Re(tr(O ρ̂))` equals `Re ⟨j| U† Γ_S⁻¹(O) U |j⟩`. -/
theorem re_trace_mul_classicalShadow (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (O : Matrix d d ℂ) (ω : ShadowOutcome d S) :
    (O * classicalShadow S hS ω).trace.re =
      ((ω.unitary.1ᴴ * shadowChannelInv S hS O * ω.unitary.1) ω.basisIdx ω.basisIdx).re :=
  congrArg Complex.re (trace_mul_classicalShadow S hS O ω)

/-- Unbiasedness of `classicalShadow`: the Born-weighted sum of `ρ̂` over `(U, j)` recovers `ρ`. -/
theorem sum_bornProb_smul_classicalShadow (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) :
    ∑ ω : ShadowOutcome d S,
      (bornProb (shadowSampleObservable S hS.nonempty hS.unitary) (CStarMatrix.ofMatrix ρ) ω : ℂ) •
        classicalShadow S hS ω = ρ := by
  have hterm : ∀ ω : ShadowOutcome d S,
      (bornProb (shadowSampleObservable S hS.nonempty hS.unitary)
        (CStarMatrix.ofMatrix ρ) ω : ℂ) • classicalShadow S hS ω =
      shadowChannelInv S hS (((S.card : ℂ)⁻¹ * (ω.unitary.1ᴴ * ρ * ω.unitary.1)
        ω.basisIdx ω.basisIdx) • (ω.unitary.1 * Matrix.single ω.basisIdx ω.basisIdx 1 *
          ω.unitary.1ᴴ)) := fun ω ↦ by
    have hconj_herm : (ω.unitary.1ᴴ * ρ * ω.unitary.1).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hρ.eq, Matrix.mul_assoc]
    have hdiag : (((ω.unitary.1ᴴ * ρ * ω.unitary.1) ω.basisIdx ω.basisIdx).re : ℂ) =
        (ω.unitary.1ᴴ * ρ * ω.unitary.1) ω.basisIdx ω.basisIdx := Complex.conj_eq_iff_re.mp (by
      simpa [Matrix.conjTranspose_apply] using congr_arg
        (fun X : Matrix d d ℂ ↦ X ω.basisIdx ω.basisIdx) hconj_herm.eq)
    rw [bornProb_shadowSampleObservable, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, hdiag, classicalShadow_apply, ← map_smul]
  simp_rw [hterm, ← map_sum]
  rw [sum_shadowOutcome S (fun V j ↦
    ((S.card : ℂ)⁻¹ * (Vᴴ * ρ * V) j j) • (V * Matrix.single j j (1 : ℂ) * Vᴴ))]
  have hchan : (∑ V ∈ S, ∑ j : d,
      ((S.card : ℂ)⁻¹ * (Vᴴ * ρ * V) j j) • (V * Matrix.single j j (1 : ℂ) * Vᴴ)) =
      shadowChannel S ρ := by
    rw [shadowChannel_apply, Matrix.empiricalShadowChannel_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun V _ ↦ by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_smul _ _ _
  rw [hchan, shadowChannelInv_shadowChannel]

/-- Born-weighted expectation of `Re(tr(O ρ̂))` equals `Re(tr(O ρ))` for Hermitian `ρ`. -/
theorem sum_bornProb_mul_re_trace_classicalShadow (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (O : Matrix d d ℂ)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) :
    ∑ ω : ShadowOutcome d S,
      bornProb (shadowSampleObservable S hS.nonempty hS.unitary) (CStarMatrix.ofMatrix ρ) ω *
        (O * classicalShadow S hS ω).trace.re = (O * ρ).trace.re := by
  conv_rhs => rw [← sum_bornProb_smul_classicalShadow S hS hρ]
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

private def shadowOutcomePMF (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (ρ : Matrix d d ℂ) (hρ : ρ.IsDensityMatrix) : PMF (ShadowOutcome d S) :=
  PMF.ofFintype (fun ω ↦ ENNReal.ofReal (bornProb
    (shadowSampleObservable S hS.nonempty hS.unitary) (CStarMatrix.ofMatrix ρ) ω)) (by
    have hcstar : CStarMatrix.IsDensityMatrix (CStarMatrix.ofMatrix ρ) := by
      rwa [CStarMatrix.isDensityMatrix_def, Equiv.symm_apply_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ bornProb_nonneg _ hcstar ω,
      sum_bornProb_eq_one _ hcstar, ENNReal.ofReal_one])

/-- Single-copy Born-rule outcome probability measure on `ShadowOutcome d S` for density matrix
`ρ`. -/
def shadowOutcomeMeasure (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (ρ : Matrix d d ℂ) (hρ : ρ.IsDensityMatrix) : Measure (ShadowOutcome d S) :=
  (shadowOutcomePMF S hS ρ hρ).toMeasure
/-- Expansion of `shadowOutcomeMeasure S hS ρ hρ` as a sum of weighted Dirac measures. -/
theorem shadowOutcomeMeasure_def (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (ρ : Matrix d d ℂ) (hρ : ρ.IsDensityMatrix) :
    shadowOutcomeMeasure S hS ρ hρ = ∑ ω : ShadowOutcome d S, ENNReal.ofReal (bornProb
      (shadowSampleObservable S hS.nonempty hS.unitary) (CStarMatrix.ofMatrix ρ) ω) •
        Measure.dirac ω := by
  ext E hE; rw [shadowOutcomeMeasure, PMF.toMeasure_apply_fintype, measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE, shadowOutcomePMF]
  by_cases hω : ω ∈ E <;> simp [hω]
/-- Probability-measure instance for `shadowOutcomeMeasure S hS ρ hρ`. -/
instance instIsProbabilityMeasureShadowOutcomeMeasure (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (ρ : Matrix d d ℂ) (hρ : ρ.IsDensityMatrix) :
    IsProbabilityMeasure (shadowOutcomeMeasure S hS ρ hρ) :=
  PMF.toMeasure.isProbabilityMeasure (shadowOutcomePMF S hS ρ hρ)
/-- Bochner integral against `shadowOutcomeMeasure S hS ρ hρ` as a finite Born-weighted sum. -/
theorem integral_shadowOutcomeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (ρ : Matrix d d ℂ) (hρ : ρ.IsDensityMatrix) (f : ShadowOutcome d S → E) :
    ∫ ω, f ω ∂shadowOutcomeMeasure S hS ρ hρ = ∑ ω : ShadowOutcome d S, bornProb
      (shadowSampleObservable S hS.nonempty hS.unitary) (CStarMatrix.ofMatrix ρ) ω • f ω := by
  have hcstar : CStarMatrix.IsDensityMatrix (CStarMatrix.ofMatrix ρ) := by
    rwa [CStarMatrix.isDensityMatrix_def, Equiv.symm_apply_apply]
  rw [shadowOutcomeMeasure, PMF.integral_eq_sum _ f]
  exact Finset.sum_congr rfl fun ω _ ↦ by simp only [shadowOutcomePMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (bornProb_nonneg _ hcstar ω)]
/-- Bochner integral form of classical-shadow unbiasedness `𝔼[ρ̂] = ρ`. -/
theorem integral_classicalShadow_eq (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (ρ : Matrix d d ℂ) (hρ : ρ.IsDensityMatrix) :
    ∫ ω, classicalShadow S hS ω ∂shadowOutcomeMeasure S hS ρ hρ = ρ := by
  rw [integral_shadowOutcomeMeasure]
  have hsmul : ∀ ω : ShadowOutcome d S, bornProb
      (shadowSampleObservable S hS.nonempty hS.unitary) (CStarMatrix.ofMatrix ρ) ω •
        classicalShadow S hS ω = (bornProb (shadowSampleObservable S hS.nonempty hS.unitary)
          (CStarMatrix.ofMatrix ρ) ω : ℂ) • classicalShadow S hS ω := fun ω ↦ by
    ext a b; simp [Complex.real_smul]
  simp_rw [hsmul]; exact sum_bornProb_smul_classicalShadow S hS hρ.isHermitian
/-- Integral form of observable unbiasedness `𝔼[Re(tr(O ρ̂))] = Re(tr(O ρ))`. -/
theorem integral_re_trace_classicalShadow (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (O : Matrix d d ℂ)
    (ρ : Matrix d d ℂ) (hρ : ρ.IsDensityMatrix) :
    ∫ ω, (O * classicalShadow S hS ω).trace.re ∂shadowOutcomeMeasure S hS ρ hρ =
      (O * ρ).trace.re := by
  rw [integral_shadowOutcomeMeasure]
  simpa only [smul_eq_mul] using sum_bornProb_mul_re_trace_classicalShadow S hS O hρ.isHermitian

end ClassicalShadowUnbiased

/-! ### 3. Single-Shadow Loss, Empirical Shadow Loss & Joint Sample-Outcome Measure -/

section ShadowEmpiricalLossDefs
variable {d Y : Type*} [Fintype d] [Fintype Y] [DecidableEq d]

/-- Single-shadow estimated loss `∑_ŷ l(y, ŷ) Re(tr(M_ŷ ρ̂))` for label `y` and outcome `ω`. -/
def singleShadowLoss (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) (y : Y) (ω : ShadowOutcome d S) : ℝ :=
  ∑ ŷ : Y, l y ŷ * (CStarMatrix.ofMatrix.symm (M ŷ) * classicalShadow S hS ω).trace.re
/-- Definitional function equality for `singleShadowLoss S hS l M`. -/
theorem singleShadowLoss_def (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (l : Y → Y → ℝ) (M : QuantumObservable d Y) : singleShadowLoss S hS l M = fun y ω ↦
      ∑ ŷ : Y, l y ŷ * (CStarMatrix.ofMatrix.symm (M ŷ) * classicalShadow S hS ω).trace.re := by rfl
/-- Evaluation of `singleShadowLoss S hS l M` at label `y` and outcome `ω`. -/
@[simp, grind =] theorem singleShadowLoss_apply (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (l : Y → Y → ℝ) (M : QuantumObservable d Y)
    (y : Y) (ω : ShadowOutcome d S) : singleShadowLoss S hS l M y ω =
      ∑ ŷ : Y, l y ŷ * (CStarMatrix.ofMatrix.symm (M ŷ) * classicalShadow S hS ω).trace.re := by rfl

private lemma abs_singleShadowLoss_le_sum (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (l : Y → Y → ℝ) (M : QuantumObservable d Y)
    (y : Y) (ω : ShadowOutcome d S) : |singleShadowLoss S hS l M y ω| ≤
      ∑ y' : Y, ∑ ω' : ShadowOutcome d S, |singleShadowLoss S hS l M y' ω'| :=
  (Finset.single_le_sum (f := fun ω' ↦ |singleShadowLoss S hS l M y ω'|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ω)).trans
    (Finset.single_le_sum (f := fun y' ↦ ∑ ω', |singleShadowLoss S hS l M y' ω'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y))

/-- Representation of `singleShadowLoss` as `Re(tr(condLossOp(y) · ρ̂))`. -/
theorem singleShadowLoss_eq_re_trace_condLossOp (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (l : Y → Y → ℝ) (M : QuantumObservable d Y)
    (y : Y) (ω : ShadowOutcome d S) : singleShadowLoss S hS l M y ω =
      (CStarMatrix.ofMatrix.symm (condLossOp l M y) * classicalShadow S hS ω).trace.re := by
  rw [singleShadowLoss_apply, ofMatrix_symm_condLossOp, Matrix.sum_mul, Matrix.trace_sum,
    Complex.re_sum]
  exact Finset.sum_congr rfl fun ŷ _ ↦ by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
/-- Conditional unbiasedness of `singleShadowLoss` given state `ρ` and label `y`. -/
theorem sum_bornProb_mul_singleShadowLoss (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (l : Y → Y → ℝ) (M : QuantumObservable d Y)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) (y : Y) :
    ∑ ω : ShadowOutcome d S,
      bornProb (shadowSampleObservable S hS.nonempty hS.unitary) (CStarMatrix.ofMatrix ρ) ω *
        singleShadowLoss S hS l M y ω = sampleLoss l M (ρ, y) := by
  simp_rw [singleShadowLoss_eq_re_trace_condLossOp]
  rw [sum_bornProb_mul_re_trace_classicalShadow S hS _ hρ,
    sampleLoss_eq_re_trace_condLossOp_mul, RCLike.re_eq_complex_re]

/-- Empirical shadow loss `(1 / n) ∑_{i=1}^n singleShadowLoss(y_i, ω_i)` across `n` shadows. -/
def shadowEmpiricalLoss {n : ℕ} (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (l : Y → Y → ℝ) (M : QuantumObservable d Y)
    (ys : Fin n → Y) (ωs : Fin n → ShadowOutcome d S) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, singleShadowLoss S hS l M (ys i) (ωs i)
/-- Definitional function equality for `shadowEmpiricalLoss`. -/
theorem shadowEmpiricalLoss_def {n : ℕ} (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (l : Y → Y → ℝ) (M : QuantumObservable d Y) :
    shadowEmpiricalLoss (n := n) S hS l M =
      fun ys ωs ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, singleShadowLoss S hS l M (ys i) (ωs i) := by rfl
/-- Evaluation of `shadowEmpiricalLoss` on label and outcome tuples. -/
@[simp, grind =] theorem shadowEmpiricalLoss_apply {n : ℕ} (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (l : Y → Y → ℝ) (M : QuantumObservable d Y)
    (ys : Fin n → Y) (ωs : Fin n → ShadowOutcome d S) : shadowEmpiricalLoss S hS l M ys ωs =
      (n : ℝ)⁻¹ * ∑ i : Fin n, singleShadowLoss S hS l M (ys i) (ωs i) := by rfl

end ShadowEmpiricalLossDefs

section JointShadowMeasure
variable {d Y : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Y]

private def shadowSampleFiber (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (s : Matrix d d ℂ × Y) :
    Measure ((Matrix d d ℂ × Y) × ShadowOutcome d S) :=
  ∑ ω : ShadowOutcome d S, ENNReal.ofReal (bornProb
    (shadowSampleObservable S hS.nonempty hS.unitary) (CStarMatrix.ofMatrix s.1) ω) •
      Measure.dirac (s, ω)

private lemma measurable_shadowSampleFiber (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) : Measurable (shadowSampleFiber (Y := Y) S hS) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  have heval : (fun s : Matrix d d ℂ × Y ↦ shadowSampleFiber S hS s E) = fun s ↦
      ∑ ω : ShadowOutcome d S, ENNReal.ofReal (bornProb
        (shadowSampleObservable S hS.nonempty hS.unitary) (CStarMatrix.ofMatrix s.1) ω) *
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, ω) := by
    ext s; rw [shadowSampleFiber, measure_finset_sum_apply]
    exact Finset.sum_congr rfl fun ω _ ↦ by
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE, Pi.one_def]
  rw [heval]; refine Finset.measurable_sum _ fun ω _ ↦ ?_
  exact (((((continuous_bornProb _ ω).comp continuous_ofMatrix).measurable).comp
    measurable_fst).ennreal_ofReal).mul
    ((measurable_const.indicator hE).comp (measurable_id.prodMk measurable_const))

/-- Joint single-sample probability measure on `(Matrix d d ℂ × Y) × ShadowOutcome d S` induced by
drawing `(ρ, y) ~ D` and measuring `ρ` with `shadowSampleObservable S hS.nonempty hS.unitary`. -/
def jointShadowSampleMeasure (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (D : Measure (Matrix d d ℂ × Y)) :
    Measure ((Matrix d d ℂ × Y) × ShadowOutcome d S) :=
  D.bind fun s ↦ ∑ ω : ShadowOutcome d S, ENNReal.ofReal (bornProb
    (shadowSampleObservable S hS.nonempty hS.unitary) (CStarMatrix.ofMatrix s.1) ω) •
      Measure.dirac (s, ω)
/-- Definitional expansion of `jointShadowSampleMeasure S hS D` as a `Measure.bind`. -/
theorem jointShadowSampleMeasure_def (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (D : Measure (Matrix d d ℂ × Y)) :
    jointShadowSampleMeasure S hS D = D.bind fun s ↦ ∑ ω : ShadowOutcome d S, ENNReal.ofReal
      (bornProb (shadowSampleObservable S hS.nonempty hS.unitary) (CStarMatrix.ofMatrix s.1) ω) •
        Measure.dirac (s, ω) := by rfl

private lemma shadowSampleFiber_eq_map (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) {s : Matrix d d ℂ × Y} (hs : s.1.IsDensityMatrix) :
    shadowSampleFiber S hS s = (shadowOutcomeMeasure S hS s.1 hs).map (fun ω ↦ (s, ω)) := by
  have hm : Measurable (fun ω : ShadowOutcome d S ↦ (s, ω)) := Measurable.of_discrete
  ext E hE; rw [Measure.map_apply hm hE, shadowOutcomeMeasure_def, shadowSampleFiber,
    measure_finset_sum_apply, measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE,
    Measure.dirac_apply' _ (hE.preimage hm)]
  by_cases hω : (s, ω) ∈ E <;> simp [hω]

/-- Under any quantum sample distribution `D`, `jointShadowSampleMeasure S hS D` is a probability
measure. -/
theorem isProbabilityMeasure_jointShadowSampleMeasure
    (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D) :
    IsProbabilityMeasure (jointShadowSampleMeasure S hS D) := by
  have := hD.isProbabilityMeasure; refine ⟨?_⟩
  change (D.bind (shadowSampleFiber S hS)) Set.univ = 1
  rw [Measure.bind_apply MeasurableSet.univ (measurable_shadowSampleFiber S hS).aemeasurable]
  have hae : (fun s ↦ shadowSampleFiber S hS s Set.univ) =ᵐ[D] fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [hD.ae_isDensityMatrix] with s hs
    rw [shadowSampleFiber_eq_map S hS hs,
      Measure.map_apply Measurable.of_discrete MeasurableSet.univ]; exact measure_univ
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

/-- Bounded measurable observables have expectations under `jointShadowSampleMeasure S hS D` given
by the Born-weighted inner sum integrated against `D`. -/
theorem integral_jointShadowSampleMeasure_of_bound (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) {D : Measure (Matrix d d ℂ × Y)}
    (hD : IsQuantumSampleDistribution D)
    {g : (Matrix d d ℂ × Y) × ShadowOutcome d S → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ p, |g p| ≤ C) :
    ∫ p, g p ∂jointShadowSampleMeasure S hS D =
      ∫ s, (∑ ω : ShadowOutcome d S, bornProb (shadowSampleObservable S hS.nonempty hS.unitary)
        (CStarMatrix.ofMatrix s.1) ω * g (s, ω)) ∂D := by
  have := isProbabilityMeasure_jointShadowSampleMeasure S hS hD
  have hint : Integrable g (jointShadowSampleMeasure S hS D) := Integrable.of_bound
    hg.aestronglyMeasurable C (Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]; exact hC p)
  change ∫ p, g p ∂D.bind (shadowSampleFiber S hS) = _
  rw [Measure.integral_bind (measurable_shadowSampleFiber S hS).aemeasurable hint]
  refine integral_congr_ae ?_; filter_upwards [hD.ae_isDensityMatrix] with s hs
  rw [shadowSampleFiber_eq_map S hS hs,
    integral_map Measurable.of_discrete.aemeasurable hg.aestronglyMeasurable,
    integral_shadowOutcomeMeasure]; simp only [smul_eq_mul]

omit [MeasurableSpace Y] in
private lemma abs_bornProd_sum_le {m : ℕ} (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) {s : Fin m → Matrix d d ℂ × Y}
    (hs : ∀ i, (s i).1.IsDensityMatrix) {C : ℝ}
    (f : (Fin m → ShadowOutcome d S) → ℝ) (hf : ∀ ωs, |f ωs| ≤ C) :
    |∑ ωs : Fin m → ShadowOutcome d S, (∏ i : Fin m, bornProb
      (shadowSampleObservable S hS.nonempty hS.unitary)
        (CStarMatrix.ofMatrix (s i).1) (ωs i)) * f ωs| ≤ |C| := by
  have hcstar : ∀ i, CStarMatrix.IsDensityMatrix (CStarMatrix.ofMatrix (s i).1) :=
    fun i ↦ by rw [CStarMatrix.isDensityMatrix_def, Equiv.symm_apply_apply]; exact hs i
  have hpn : ∀ ωs : Fin m → ShadowOutcome d S, 0 ≤ ∏ i : Fin m, bornProb
      (shadowSampleObservable S hS.nonempty hS.unitary) (CStarMatrix.ofMatrix (s i).1) (ωs i) :=
    fun ωs ↦ Finset.prod_nonneg fun i _ ↦ bornProb_nonneg _ (hcstar i) (ωs i)
  have hsum : (∑ ωs : Fin m → ShadowOutcome d S, ∏ i : Fin m, bornProb
      (shadowSampleObservable S hS.nonempty hS.unitary)
        (CStarMatrix.ofMatrix (s i).1) (ωs i)) = 1 := by
    rw [← Fintype.prod_sum (fun (i : Fin m) (ω : ShadowOutcome d S) ↦ bornProb
      (shadowSampleObservable S hS.nonempty hS.unitary) (CStarMatrix.ofMatrix (s i).1) ω)]
    exact Finset.prod_eq_one fun i _ ↦ sum_bornProb_eq_one _ (hcstar i)
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun ωs _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hsum, one_mul]))
  rw [abs_mul, abs_of_nonneg (hpn ωs)]
  exact mul_le_mul_of_nonneg_left ((hf ωs).trans (le_abs_self C)) (hpn ωs)

/-- Product-measure expectation bridge equating expectations over `n` i.i.d. draws from
`jointShadowSampleMeasure S hS D` with the factored single-copy Born-sum integral over `D^n`. -/
theorem integral_pi_jointShadowSampleMeasure {n : ℕ}
    (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D)
    {F : (Fin n → (Matrix d d ℂ × Y) × ShadowOutcome d S) → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ z, |F z| ≤ C) :
    ∫ z, F z ∂Measure.pi (fun _ : Fin n ↦ jointShadowSampleMeasure S hS D) =
      ∫ s : Fin n → Matrix d d ℂ × Y, (∑ ωs : Fin n → ShadowOutcome d S, (∏ i : Fin n,
        bornProb (shadowSampleObservable S hS.nonempty hS.unitary)
          (CStarMatrix.ofMatrix (s i).1) (ωs i)) * F (fun i ↦ (s i, ωs i)))
            ∂Measure.pi (fun _ : Fin n ↦ D) := by
  have := hD.isProbabilityMeasure; have := isProbabilityMeasure_jointShadowSampleMeasure S hS hD
  induction n with
  | zero =>
    have hc₁ : F = fun _ ↦ F Fin.elim0 := funext fun z ↦ congrArg F (Subsingleton.elim _ _)
    have hc₂ : (fun s : Fin 0 → Matrix d d ℂ × Y ↦ ∑ ωs : Fin 0 → ShadowOutcome d S,
        (∏ i : Fin 0, bornProb (shadowSampleObservable S hS.nonempty hS.unitary)
          (CStarMatrix.ofMatrix (s i).1) (ωs i)) * F (fun i ↦ (s i, ωs i))) =
        fun _ ↦ F Fin.elim0 := funext fun s ↦ by
      have : Unique (Fin 0 → ShadowOutcome d S) := Pi.uniqueOfIsEmpty _
      rw [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      exact congrArg F (Subsingleton.elim _ _)
    rw [hc₂, hc₁, integral_const, integral_const, probReal_univ, probReal_univ]
  | succ n ih =>
    let μ := jointShadowSampleMeasure S hS D
    let eZ := MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ (Matrix d d ℂ × Y) × ShadowOutcome d S) 0
    let eS := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Matrix d d ℂ × Y) 0
    let eΩ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ShadowOutcome d S) 0
    have hmpZ := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm
    have hmpS := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ D) 0).symm
    have hintZ : Integrable (fun q ↦ F (eZ.symm q)) (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) :=
      Integrable.of_bound (hF.comp eZ.symm.measurable).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hC _)
    rw [← hmpZ.integral_comp', integral_prod _ hintZ]
    have hinner : ∀ p₀, (∫ z', F (eZ.symm (p₀, z')) ∂Measure.pi (fun _ : Fin n ↦ μ)) =
        ∫ s' : Fin n → Matrix d d ℂ × Y, (∑ ωs' : Fin n → ShadowOutcome d S, (∏ i : Fin n,
          bornProb (shadowSampleObservable S hS.nonempty hS.unitary)
            (CStarMatrix.ofMatrix (s' i).1) (ωs' i)) *
            F (Fin.cons p₀ (fun i ↦ (s' i, ωs' i)))) ∂Measure.pi (fun _ : Fin n ↦ D) := fun p₀ ↦ by
      have heq : (fun z' ↦ F (eZ.symm (p₀, z'))) = fun z' ↦ F (Fin.cons p₀ z') :=
        funext fun _ ↦ by rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
      have hm₀ : Measurable (fun z' ↦ F (Fin.cons p₀ z')) :=
        heq ▸ (hF.comp eZ.symm.measurable).comp (measurable_const.prodMk measurable_id)
      rw [heq]; exact ih hm₀ (fun _ ↦ hC _)
    simp_rw [hinner]
    let H : ((Matrix d d ℂ × Y) × ShadowOutcome d S) × (Fin n → Matrix d d ℂ × Y) → ℝ := fun q ↦
      ∑ ωs' : Fin n → ShadowOutcome d S, (∏ i : Fin n, bornProb
        (shadowSampleObservable S hS.nonempty hS.unitary)
          (CStarMatrix.ofMatrix (q.2 i).1) (ωs' i)) * F (Fin.cons q.1 (fun i ↦ (q.2 i, ωs' i)))
    have hH_meas : Measurable H := Finset.measurable_sum _ fun ωs' _ ↦
      (Finset.measurable_prod _ fun i _ ↦
        (((continuous_bornProb _ (ωs' i)).comp continuous_ofMatrix).measurable).comp
          (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))).mul
        (hF.comp (measurable_pi_iff.mpr fun j ↦ Fin.cases (by simpa using measurable_fst)
          (fun i ↦ by
            simp only [Fin.cons_succ]
            exact ((measurable_pi_apply i).comp measurable_snd).prodMk measurable_const) j))
    have hae_dn : ∀ᵐ s' : Fin n → Matrix d d ℂ × Y ∂Measure.pi (fun _ : Fin n ↦ D),
        ∀ i : Fin n, (s' i).1.IsDensityMatrix := Filter.eventually_all.mpr fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ D) i).ae hD.ae_isDensityMatrix
    have hH_ae : ∀ p₀, ∀ᵐ s' ∂Measure.pi (fun _ : Fin n ↦ D), |H (p₀, s')| ≤ |C| := fun p₀ ↦ by
      filter_upwards [hae_dn] with s' hs'; exact abs_bornProd_sum_le S hS hs' _ fun _ ↦ hC _
    have hintH : ∀ p₀, Integrable (fun s' ↦ H (p₀, s')) (Measure.pi (fun _ : Fin n ↦ D)) :=
      fun p₀ ↦ Integrable.of_bound
        (hH_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable |C|
        (by filter_upwards [hH_ae p₀] with _ hs'; rwa [Real.norm_eq_abs])
    change ∫ p₀, (∫ s', H (p₀, s') ∂Measure.pi (fun _ : Fin n ↦ D)) ∂μ = _
    rw [integral_jointShadowSampleMeasure_of_bound S hS hD
      (hH_meas.stronglyMeasurable.integral_prod_right').measurable (fun p₀ ↦
        abs_integral_le_integral_abs.trans ((integral_mono_ae (hintH p₀).abs
          (integrable_const |C|) (hH_ae p₀)).trans_eq
            (by rw [integral_const, probReal_univ, one_smul])))]
    let K : (Fin (n + 1) → Matrix d d ℂ × Y) → ℝ := fun s ↦
      ∑ ωs : Fin (n + 1) → ShadowOutcome d S, (∏ i : Fin (n + 1), bornProb
        (shadowSampleObservable S hS.nonempty hS.unitary)
          (CStarMatrix.ofMatrix (s i).1) (ωs i)) * F (fun i ↦ (s i, ωs i))
    have hK_meas : Measurable K := Finset.measurable_sum _ fun ωs _ ↦
      (Finset.measurable_prod _ fun i _ ↦
        (((continuous_bornProb _ (ωs i)).comp continuous_ofMatrix).measurable).comp
          (measurable_fst.comp (measurable_pi_apply i))).mul
        (hF.comp (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).prodMk measurable_const))
    have hae_ds : ∀ᵐ s : Fin (n + 1) → Matrix d d ℂ × Y ∂Measure.pi (fun _ : Fin (n + 1) ↦ D),
        ∀ i : Fin (n + 1), (s i).1.IsDensityMatrix := Filter.eventually_all.mpr fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin (n + 1) ↦ D) i).ae hD.ae_isDensityMatrix
    have hintK : Integrable K (Measure.pi fun _ : Fin (n + 1) ↦ D) :=
      Integrable.of_bound hK_meas.aestronglyMeasurable |C| (by
        filter_upwards [hae_ds] with s hs; rw [Real.norm_eq_abs]
        exact abs_bornProd_sum_le S hS hs _ fun _ ↦ hC _)
    change _ = ∫ s, K s ∂Measure.pi (fun _ : Fin (n + 1) ↦ D)
    rw [(hmpS.integral_comp' K).symm, integral_prod (fun q ↦ K (eS.symm q))
      ((hmpS.integrable_comp hintK.aestronglyMeasurable).mpr hintK)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s₀ ↦ ?_)
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun ω₀ _ ↦ (hintH (s₀, ω₀)).const_mul _]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s' ↦ ?_)
    dsimp only [H, K]; simp_rw [Finset.mul_sum]
    rw [← Equiv.sum_comp eΩ.symm.toEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω₀ _ ↦ Finset.sum_congr rfl fun ωs' _ ↦ ?_
    have heS : eS.symm (s₀, s') = Fin.cons s₀ s' :=
      MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons s₀ s'
    have heΩ : eΩ.symm.toEquiv (ω₀, ωs') = Fin.cons ω₀ ωs' :=
      MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons ω₀ ωs'
    have hcons_eq : Fin.cons (s₀, ω₀) (fun i : Fin n ↦ (s' i, ωs' i)) =
        fun i : Fin (n + 1) ↦ (eS.symm (s₀, s') i, eΩ.symm.toEquiv (ω₀, ωs') i) := by
      rw [heS, heΩ]; ext j <;> exact Fin.cases rfl (fun _ ↦ rfl) j
    rw [hcons_eq, heS, heΩ, Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring

end JointShadowMeasure

section ShadowEmpiricalLossUnbiased
variable {d Y : Type*} [Fintype d] [Fintype Y] [DecidableEq d]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

private lemma measurable_singleShadowLoss_joint (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (l : Y → Y → ℝ) (M : QuantumObservable d Y) :
    Measurable fun p : (Matrix d d ℂ × Y) × ShadowOutcome d S ↦
      singleShadowLoss S hS l M p.1.2 p.2 :=
  (measurable_of_finite fun q : Y × ShadowOutcome d S ↦ singleShadowLoss S hS l M q.1 q.2).comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

/-- Single-sample expectation of `singleShadowLoss` under `jointShadowSampleMeasure S hS D` equals
`genLoss D l M`. -/
theorem integral_singleShadowLoss_eq_genLoss (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) {D : Measure (Matrix d d ℂ × Y)}
    (hD : IsQuantumSampleDistribution D) (l : Y → Y → ℝ) (M : QuantumObservable d Y) :
    ∫ p, singleShadowLoss S hS l M p.1.2 p.2 ∂jointShadowSampleMeasure S hS D = genLoss D l M := by
  rw [integral_jointShadowSampleMeasure_of_bound S hS hD
    (measurable_singleShadowLoss_joint S hS l M)
    (fun p ↦ abs_singleShadowLoss_le_sum S hS l M p.1.2 p.2), genLoss_apply]
  refine integral_congr_ae ?_; filter_upwards [hD.ae_isDensityMatrix] with s hs
  exact sum_bornProb_mul_singleShadowLoss S hS l M hs.isHermitian s.2

/-- Unbiasedness of `shadowEmpiricalLoss` over `n > 0` i.i.d. draws from
`jointShadowSampleMeasure S hS D`. -/
theorem shadowEmpiricalLoss_unbiased {n : ℕ} (hn : 0 < n) (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) {D : Measure (Matrix d d ℂ × Y)}
    (hD : IsQuantumSampleDistribution D) (l : Y → Y → ℝ) (M : QuantumObservable d Y) :
    ∫ z : Fin n → (Matrix d d ℂ × Y) × ShadowOutcome d S,
      shadowEmpiricalLoss S hS l M (fun i ↦ (z i).1.2) (fun i ↦ (z i).2)
        ∂Measure.pi (fun _ ↦ jointShadowSampleMeasure S hS D) = genLoss D l M := by
  let μ := jointShadowSampleMeasure S hS D
  have := isProbabilityMeasure_jointShadowSampleMeasure S hS hD
  let C := ∑ y' : Y, ∑ ω' : ShadowOutcome d S, |singleShadowLoss S hS l M y' ω'|
  have hcoord_int : ∀ i : Fin n, Integrable
      (fun z : Fin n → (Matrix d d ℂ × Y) × ShadowOutcome d S ↦
        singleShadowLoss S hS l M (z i).1.2 (z i).2) (Measure.pi fun _ ↦ μ) := fun i ↦
    Integrable.of_bound ((measurable_singleShadowLoss_joint S hS l M).comp
      (measurable_pi_apply i)).aestronglyMeasurable C (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]; exact abs_singleShadowLoss_le_sum S hS l M (z i).1.2 (z i).2)
  simp only [shadowEmpiricalLoss_apply]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hcoord_int i]
  have heval : ∀ i : Fin n,
      (∫ z : Fin n → (Matrix d d ℂ × Y) × ShadowOutcome d S,
        singleShadowLoss S hS l M (z i).1.2 (z i).2 ∂Measure.pi (fun _ ↦ μ)) =
      genLoss D l M := fun i ↦ by
    have hmp := measurePreserving_eval (μ := fun _ : Fin n ↦ μ) i
    have hmap : AEStronglyMeasurable
        (fun p : (Matrix d d ℂ × Y) × ShadowOutcome d S ↦ singleShadowLoss S hS l M p.1.2 p.2)
        ((Measure.pi fun _ : Fin n ↦ μ).map (Function.eval i)) := by
      rw [hmp.map_eq]; exact (measurable_singleShadowLoss_joint S hS l M).aestronglyMeasurable
    rw [← integral_singleShadowLoss_eq_genLoss S hS hD l M]
    exact (integral_map (measurable_pi_apply i).aemeasurable hmap).symm.trans (by rw [hmp.map_eq])
  simp_rw [heval]; simp [Nat.cast_ne_zero.mpr hn.ne']

end ShadowEmpiricalLossUnbiased

/-! ### 4. Traceless Projection, Shadow Norm & Unitary 3-Design Bound -/

section ShadowNorm
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Traceless part `O - (tr(O) / |d|) I` of an operator `O : Matrix d d ℂ`. -/
def tracelessPart (O : Matrix d d ℂ) : Matrix d d ℂ := O - (O.trace / (Fintype.card d : ℂ)) • 1
/-- Definitional expansion of `tracelessPart O`. -/
theorem tracelessPart_def (O : Matrix d d ℂ) :
    tracelessPart O = O - (O.trace / (Fintype.card d : ℂ)) • 1 := by rfl
/-- Hermiticity of `tracelessPart O` when `O` is Hermitian. -/
theorem isHermitian_tracelessPart {O : Matrix d d ℂ} (hO : O.IsHermitian) :
    (tracelessPart O).IsHermitian := by
  have htr : star O.trace = O.trace := by rw [← Matrix.trace_conjTranspose, hO.eq]
  rw [tracelessPart_def, Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hO.eq, star_div₀, htr, star_natCast]
/-- The traceless projection `tracelessPart O` always has zero trace. -/
@[simp] theorem trace_tracelessPart (O : Matrix d d ℂ) : (tracelessPart O).trace = 0 := by
  by_cases hd : Fintype.card d = 0
  · have : IsEmpty d := Fintype.card_eq_zero_iff.mp hd; simp [Matrix.trace]
  · rw [tracelessPart_def, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd), sub_self]

/-- Subtracting `(tr(O) / |d|) I` leaves centered deviations `Re(tr(O ρ̂)) - Re(tr(O ρ))` invariant
for every unit-trace density matrix `ρ`. -/
theorem re_trace_classicalShadow_sub_eq_tracelessPart (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (O : Matrix d d ℂ)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) (ω : ShadowOutcome d S) :
    (O * classicalShadow S hS ω).trace.re - (O * ρ).trace.re =
      (tracelessPart O * classicalShadow S hS ω).trace.re - (tracelessPart O * ρ).trace.re := by
  let c : ℂ := O.trace / (Fintype.card d : ℂ)
  have hO_decomp : O = tracelessPart O + c • 1 := by simp [tracelessPart_def, c]
  have h1 : (O * classicalShadow S hS ω).trace =
      (tracelessPart O * classicalShadow S hS ω).trace + c := by
    conv_lhs => rw [hO_decomp]
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      trace_classicalShadow, smul_eq_mul, mul_one]
  have h2 : (O * ρ).trace = (tracelessPart O * ρ).trace + c := by
    conv_lhs => rw [hO_decomp]
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      hρ.trace, smul_eq_mul, mul_one]
  rw [h1, h2, Complex.add_re, Complex.add_re]; ring

/-- Squared shadow norm `sup_{σ ∈ D(H)} empiricalShadowThirdMoment S σ (Γ_S⁻¹(O))`. -/
def shadowNormSq (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (O : Matrix d d ℂ) : ℝ :=
  sSup ((fun σ : Matrix d d ℂ ↦ Matrix.empiricalShadowThirdMoment S σ (shadowChannelInv S hS O)) ''
    {σ : Matrix d d ℂ | σ.IsDensityMatrix})
/-- Definitional expansion of `shadowNormSq S hS O`. -/
theorem shadowNormSq_def (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (O : Matrix d d ℂ) : shadowNormSq S hS O = sSup ((fun σ : Matrix d d ℂ ↦
      Matrix.empiricalShadowThirdMoment S σ (shadowChannelInv S hS O)) ''
        {σ : Matrix d d ℂ | σ.IsDensityMatrix}) := by rfl
/-- Shadow norm `‖O‖_shadow = √(shadowNormSq S hS O)` of an operator `O`. -/
def shadowNorm (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (O : Matrix d d ℂ) : ℝ := Real.sqrt (shadowNormSq S hS O)
/-- Definitional expansion of `shadowNorm S hS O`. -/
theorem shadowNorm_def (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (O : Matrix d d ℂ) : shadowNorm S hS O = Real.sqrt (shadowNormSq S hS O) := by rfl

private lemma bddAbove_empiricalShadowThirdMoment (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (A : Matrix d d ℂ) :
    BddAbove ((fun σ : Matrix d d ℂ ↦ Matrix.empiricalShadowThirdMoment S σ A) ''
      {σ : Matrix d d ℂ | σ.IsDensityMatrix}) := by
  refine ⟨(S.card : ℝ)⁻¹ * ∑ V ∈ S, ∑ j : d, (((Vᴴ * A * V) j j).re) ^ 2, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  dsimp only; rw [Matrix.empiricalShadowThirdMoment_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun V hV ↦ Finset.sum_le_sum fun j _ ↦ ?_)
    (by positivity)
  have hρ := isDensityMatrix_conj_unitary hσ (hS.unitary V hV)
  have hsum : ∑ k : d, ((Vᴴ * σ * V) k k).re = 1 := by
    simpa [Matrix.trace] using congrArg Complex.re hρ.trace
  have hle1 : ((Vᴴ * σ * V) j j).re ≤ 1 := hsum ▸ Finset.single_le_sum
    (f := fun k : d ↦ ((Vᴴ * σ * V) k k).re)
    (fun k _ ↦ (Complex.nonneg_iff.mp hρ.posSemidef.diag_nonneg).1) (Finset.mem_univ j)
  nlinarith [sq_nonneg (((Vᴴ * A * V) j j).re)]

/-- Every density matrix `σ` yields an empirical third moment bounded by `shadowNormSq S hS O`. -/
theorem le_shadowNormSq_of_isDensityMatrix (S : Finset (Matrix d d ℂ))
    (hS : IsTomographicallyComplete S) (O : Matrix d d ℂ)
    {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) :
    Matrix.empiricalShadowThirdMoment S σ (shadowChannelInv S hS O) ≤ shadowNormSq S hS O :=
  le_csSup (bddAbove_empiricalShadowThirdMoment S hS (shadowChannelInv S hS O)) ⟨σ, hσ, rfl⟩
/-- Nonnegativity of `shadowNormSq S hS O`. -/
theorem shadowNormSq_nonneg (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (O : Matrix d d ℂ) : 0 ≤ shadowNormSq S hS O := by
  by_cases hd : Nonempty d
  · obtain ⟨i₀⟩ := hd; have hσ₀ := isDensityMatrix_single_diag i₀
    exact (Matrix.empiricalShadowThirdMoment_nonneg S hσ₀.posSemidef _).trans
      (le_shadowNormSq_of_isDensityMatrix S hS O hσ₀)
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have hempty : {σ : Matrix d d ℂ | σ.IsDensityMatrix} = ∅ := by
      ext σ; simp [Matrix.isDensityMatrix_iff, Matrix.trace]
    rw [shadowNormSq_def, hempty, Set.image_empty, Real.sSup_empty]
/-- Nonnegativity of `shadowNorm S hS O`. -/
theorem shadowNorm_nonneg (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (O : Matrix d d ℂ) : 0 ≤ shadowNorm S hS O := Real.sqrt_nonneg _
/-- Squaring `shadowNorm S hS O` recovers `shadowNormSq S hS O`. -/
@[simp] theorem sq_shadowNorm (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (O : Matrix d d ℂ) : (shadowNorm S hS O) ^ 2 = shadowNormSq S hS O :=
  Real.sq_sqrt (shadowNormSq_nonneg S hS O)

/-- Hilbert–Schmidt upper bound on `shadowNormSq` for any unitary `3`-design `S` and Hermitian
observable `O`. -/
theorem shadowNormSq_le_three_trace_sq_of_isUnitaryDesign_three {S : Finset (Matrix d d ℂ)}
    (h3 : Matrix.IsUnitaryDesign 3 S) {O : Matrix d d ℂ} (hO : O.IsHermitian) :
    shadowNormSq S (isTomographicallyComplete_of_isUnitaryDesign_three h3) O ≤
      3 * (O * O).trace.re := by
  let h2 := isUnitaryDesign_two_of_three_any h3
  by_cases hd : Nonempty d
  · obtain ⟨i₀⟩ := hd; rw [shadowNormSq_def]
    refine csSup_le ⟨_, ⟨Matrix.single i₀ i₀ 1, isDensityMatrix_single_diag i₀, rfl⟩⟩ ?_
    rintro _ ⟨σ, hσ, rfl⟩; rw [shadowChannelInv_eq_twoDesignShadowInverse h2 O]
    exact Matrix.empiricalShadowThirdMoment_twoDesignShadowInverse_le_three_trace_sq h3 hσ hO
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have hempty : {σ : Matrix d d ℂ | σ.IsDensityMatrix} = ∅ := by
      ext σ; simp [Matrix.isDensityMatrix_iff, Matrix.trace]
    rw [shadowNormSq_def, hempty, Set.image_empty, Real.sSup_empty]; simp [Matrix.trace]
/-- Hilbert–Schmidt upper bound `‖O‖_shadow ≤ √(3 Re(tr(O²)))` for any unitary `3`-design `S` and
Hermitian observable `O`. -/
theorem shadowNorm_le_sqrt_three_trace_sq_of_isUnitaryDesign_three {S : Finset (Matrix d d ℂ)}
    (h3 : Matrix.IsUnitaryDesign 3 S) {O : Matrix d d ℂ} (hO : O.IsHermitian) :
    shadowNorm S (isTomographicallyComplete_of_isUnitaryDesign_three h3) O ≤
      Real.sqrt (3 * (O * O).trace.re) :=
  Real.sqrt_le_sqrt (shadowNormSq_le_three_trace_sq_of_isUnitaryDesign_three h3 hO)

end ShadowNorm

end Papers.arxiv_2408_12683
