module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nöller, Nikolai Miklin, Martin Kliesch,
   Mariami Gachechiladze, "Classical certification of quantum gates under the dimension
   assumption", arXiv:2401.17006, https://arxiv.org/abs/2401.17006, DOI:
   https://doi.org/10.22331/q-2025-08-08-1825. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17006.SGateSelfTest
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-testing of a universal single-qubit gate set

This module formalizes Section 3.3 (`main.tex:505-607`) of Nöller, Miklin, Kliesch, and
Gachechiladze (`arXiv:2401.17006`):

- **Theorem 5** (`selftest_universal_gate_set`, `th:universal`, `main.tex:534-555`): ideal
  self-testing of the universal single-qubit gate set `{S, S†, H, √S}` (where `√S ∈ {T, ZT}`)
  together with the initial state `|+⟩⟨+|` and measurement `(|+⟩⟨+|, |-⟩⟨-|)` from the twelve
  deterministic sequences `univGateSequences` (`eq:X_uni`) and outcomes `univGateOutcome`
  (`eq:outcomes_uni`) under any strictly positive sampling distribution `μ`.
- Exact completeness (`univTargetModel_passProb_eq_one`) for both `T` and `ZT` target models
  and their complex-conjugated variants.
-/

public section

namespace Papers.arxiv_2401_17006

open Matrix Finset
open scoped ComplexOrder

/-! ### Helper states, channel conjugation, and gate identities -/

section UnivHelpers

/-- The `|+i⟩ = (|0⟩ + i |1⟩) / √2 = S |+⟩` state vector. -/
private noncomputable def ketPlusI : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b ↦ (if b then Complex.I else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- The `|-i⟩ = (|0⟩ - i |1⟩) / √2 = S† |+⟩` state vector. -/
private noncomputable def ketMinusI : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b ↦ (if b then -Complex.I else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- Computational basis state `|0⟩`. -/
private noncomputable def ket0 : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b ↦ if b then 0 else 1

/-- Computational basis state `|1⟩`. -/
private noncomputable def ket1 : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b ↦ if b then 1 else 0

private theorem inv_sqrt2_sq :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem inv_sqrt2_pow2 :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [sq]; exact inv_sqrt2_sq

private theorem sqrt2_c_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private theorem sqrt2_c_pow4 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = 4 := by
  calc
    ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) ^ 2 := by ring
    _ = 4 := by rw [sqrt2_c_sq]; norm_num

private theorem inv_sqrt2_c_sq : (((Real.sqrt 2 : ℝ) : ℂ) ^ 2)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [sqrt2_c_sq]

private theorem trace_mul_conj (P A X : Matrix Bool Bool ℂ) :
    (P * (A * X * Aᴴ)).trace = (X * (Aᴴ * P * A)).trace := by
  calc
    (P * (A * X * Aᴴ)).trace = ((P * A * X) * Aᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (Aᴴ * (P * A * X)).trace := Matrix.trace_mul_comm _ _
    _ = ((Aᴴ * P * A) * X).trace := by simp only [Matrix.mul_assoc]
    _ = (X * (Aᴴ * P * A)).trace := Matrix.trace_mul_comm _ _

private theorem applySequence_five {X A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (m : QuantumModel X A ι) (x₁ x₂ x₃ x₄ x₅ : X) :
    m.applySequence [x₁, x₂, x₃, x₄, x₅] =
      m.channel x₅ (m.channel x₄ (m.channel x₃ (m.channel x₂ (m.channel x₁ m.state)))) := by
  have h5 : [x₁, x₂, x₃, x₄, x₅] = [x₁, x₂, x₃, x₄] ++ [x₅] := rfl
  have h4 : [x₁, x₂, x₃, x₄] = [x₁, x₂, x₃] ++ [x₄] := rfl
  rw [h5, QuantumModel.applySequence_snoc, h4, QuantumModel.applySequence_snoc,
    QuantumModel.applySequence_triple]

private theorem norm_ketPlusI : ‖ketPlusI‖ = 1 := by
  have hsq : ‖ketPlusI‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [ketPlusI, WithLp.ofLp_toLp, ↓reduceIte, Bool.false_eq_true, one_mul, norm_mul,
      Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg ketPlusI]

private theorem norm_ketMinusI : ‖ketMinusI‖ = 1 := by
  have hsq : ‖ketMinusI‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [ketMinusI, WithLp.ofLp_toLp, ↓reduceIte, Bool.false_eq_true, one_mul, norm_mul,
      norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg ketMinusI]

private theorem inner_ketPlusI_ketMinusI : inner ℂ ketPlusI ketMinusI = 0 := by
  rw [inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool]
  simp only [ketPlusI, ketMinusI, WithLp.ofLp_toLp, Pi.star_apply, ↓reduceIte, Bool.false_eq_true,
    one_mul, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem norm_ket0 : ‖ket0‖ = 1 := by
  have hsq : ‖ket0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp [ket0]
  nlinarith [norm_nonneg ket0]

private theorem norm_ket1 : ‖ket1‖ = 1 := by
  have hsq : ‖ket1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp [ket1]
  nlinarith [norm_nonneg ket1]

private theorem inner_ket0_ket1 : inner ℂ ket0 ket1 = 0 := by
  rw [inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool]
  simp [ket0, ket1]

private theorem sGate_conj_projPlus :
    sGate * projPlus * sGateᴴ = Cslib.Quantum.pureState ketPlusI := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, projPlus_apply,
      Cslib.Quantum.pureState_apply, ketPlusI] <;>
    ring_nf <;>
    simp [inv_sqrt2_c_sq]

private theorem sGateDag_conj_projPlus :
    sGateᴴ * projPlus * sGate = Cslib.Quantum.pureState ketMinusI := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, projPlus_apply,
      Cslib.Quantum.pureState_apply, ketMinusI] <;>
    ring_nf <;>
    simp [inv_sqrt2_c_sq]

private theorem sGateDag_conj_projMinus :
    sGateᴴ * projMinus * sGate = Cslib.Quantum.pureState ketPlusI := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, projMinus_apply,
      Cslib.Quantum.pureState_apply, ketPlusI] <;>
    ring_nf <;>
    simp [inv_sqrt2_c_sq]

private theorem sGate_conj_projMinus :
    sGate * projMinus * sGateᴴ = Cslib.Quantum.pureState ketMinusI := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, projMinus_apply,
      Cslib.Quantum.pureState_apply, ketMinusI] <;>
    ring_nf <;>
    simp [inv_sqrt2_c_sq]

private theorem hGate_conj_projPlus :
    hGate * projPlus * hGateᴴ = Cslib.Quantum.pureState ket0 := by
  ext a b
  cases a <;> cases b
  · simp [Cslib.Quantum.Gate.hadamardMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      projPlus_apply, Cslib.Quantum.pureState_apply, ket0]
    ring_nf
    simp [inv_sqrt2_c_sq]
  · simp [Cslib.Quantum.Gate.hadamardMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      projPlus_apply, Cslib.Quantum.pureState_apply, ket0]
  · simp [Cslib.Quantum.Gate.hadamardMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      projPlus_apply, Cslib.Quantum.pureState_apply, ket0]
  · simp [Cslib.Quantum.Gate.hadamardMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      projPlus_apply, Cslib.Quantum.pureState_apply, ket0]

private theorem hGate_conj_projMinus :
    hGate * projMinus * hGateᴴ = Cslib.Quantum.pureState ket1 := by
  ext a b
  cases a <;> cases b
  · simp [Cslib.Quantum.Gate.hadamardMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      projMinus_apply, Cslib.Quantum.pureState_apply, ket1]
  · simp [Cslib.Quantum.Gate.hadamardMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      projMinus_apply, Cslib.Quantum.pureState_apply, ket1]
  · simp [Cslib.Quantum.Gate.hadamardMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      projMinus_apply, Cslib.Quantum.pureState_apply, ket1]
    ring
  · simp [Cslib.Quantum.Gate.hadamardMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      projMinus_apply, Cslib.Quantum.pureState_apply, ket1]
    ring_nf
    simp [inv_sqrt2_c_sq]

private theorem hGate_conj_ket0 :
    hGate * Cslib.Quantum.pureState ket0 * hGateᴴ = projPlus := by
  ext a b
  cases a <;> cases b <;>
    simp [Cslib.Quantum.Gate.hadamardMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      projPlus_apply, Cslib.Quantum.pureState_apply, ket0] <;>
    ring_nf <;>
    simp [inv_sqrt2_c_sq]

private theorem hGate_conj_ket1 :
    hGate * Cslib.Quantum.pureState ket1 * hGateᴴ = projMinus := by
  ext a b
  cases a <;> cases b <;>
    simp [Cslib.Quantum.Gate.hadamardMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      projMinus_apply, Cslib.Quantum.pureState_apply, ket1] <;>
    ring_nf <;>
    simp [inv_sqrt2_c_sq]

private theorem zGate_conj_projPlus :
    zGate * projPlus * zGateᴴ = projMinus := by
  ext a b
  cases a <;> cases b <;>
    simp [Cslib.Quantum.pauliZ_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      projPlus_apply, projMinus_apply]

private theorem xGate_conj_projPlus :
    xGate * projPlus * xGateᴴ = projPlus := by
  ext a b
  cases a <;> cases b <;>
    simp [Cslib.Quantum.pauliX_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      projPlus_apply]

private theorem xGate_conj_projMinus :
    xGate * projMinus * xGateᴴ = projMinus := by
  ext a b
  cases a <;> cases b <;>
    simp [Cslib.Quantum.pauliX_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      projMinus_apply]

private theorem optConj_sGate_sq (c : Bool) : optConj c sGate * optConj c sGate = zGate := by
  cases c
  · simp only [optConj_false]; exact sGate_mul_sGate
  · ext a b
    cases a <;> cases b <;>
      simp [optConj_true, matConj_apply, Matrix.mul_apply, Cslib.Quantum.pauliZ_apply]

/-- Conjugate a quantum channel `Λ` by a unitary `W`: `X ↦ W * Λ(Wᴴ * X * W) * Wᴴ`. -/
private noncomputable def conjChannel (W : Matrix Bool Bool ℂ)
    (hW : W ∈ Matrix.unitaryGroup Bool ℂ) (Λ : QuantumChannel Bool) : QuantumChannel Bool :=
  (QuantumChannel.ofUnitary W hW).comp
    (Λ.comp (QuantumChannel.ofUnitary Wᴴ (unitaryGroup_conjTranspose hW)))

private theorem conjChannel_apply (W : Matrix Bool Bool ℂ)
    (hW : W ∈ Matrix.unitaryGroup Bool ℂ) (Λ : QuantumChannel Bool) (X : Matrix Bool Bool ℂ) :
    conjChannel W hW Λ X = W * Λ (Wᴴ * X * W) * Wᴴ := by
  simp [conjChannel]

private theorem conjChannel_ofUnitary_iff (W : Matrix Bool Bool ℂ)
    (hW : W ∈ Matrix.unitaryGroup Bool ℂ) (Λ : QuantumChannel Bool)
    (V : Matrix Bool Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ) :
    conjChannel Wᴴ (unitaryGroup_conjTranspose hW) Λ = QuantumChannel.ofUnitary V hV ↔
      Λ = QuantumChannel.ofUnitary (W * V * Wᴴ) (unitaryGroup_conj hW hV) := by
  have hW1 : W * Wᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW
  have hW2 : Wᴴ * W = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
  constructor
  · intro h
    refine QuantumChannel.ext (LinearMap.ext fun X ↦ ?_)
    change Λ X = QuantumChannel.ofUnitary (W * V * Wᴴ) (unitaryGroup_conj hW hV) X
    have hX := congrArg (fun C : QuantumChannel Bool ↦ W * C (Wᴴ * X * W) * Wᴴ) h
    simp only [conjChannel_apply, QuantumChannel.ofUnitary_apply,
      Matrix.conjTranspose_conjTranspose] at hX
    have hlhs : W * (Wᴴ * Λ (W * (Wᴴ * X * W) * Wᴴ) * W) * Wᴴ = Λ X := by
      have h1 : W * (Wᴴ * X * W) * Wᴴ = X := by
        calc
          W * (Wᴴ * X * W) * Wᴴ = (W * Wᴴ) * X * (W * Wᴴ) := by simp only [Matrix.mul_assoc]
          _ = X := by rw [hW1, Matrix.one_mul, Matrix.mul_one]
      rw [h1]
      calc
        W * (Wᴴ * Λ X * W) * Wᴴ = (W * Wᴴ) * Λ X * (W * Wᴴ) := by simp only [Matrix.mul_assoc]
        _ = Λ X := by rw [hW1, Matrix.one_mul, Matrix.mul_one]
    have hrhs : W * (V * (Wᴴ * X * W) * Vᴴ) * Wᴴ =
        (W * V * Wᴴ) * X * (W * V * Wᴴ)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [QuantumChannel.ofUnitary_apply, ← hrhs, ← hlhs, hX]
  · intro h
    refine QuantumChannel.ext (LinearMap.ext fun X ↦ ?_)
    change conjChannel Wᴴ (unitaryGroup_conjTranspose hW) Λ X =
      QuantumChannel.ofUnitary V hV X
    rw [conjChannel_apply, h, QuantumChannel.ofUnitary_apply, QuantumChannel.ofUnitary_apply,
      Matrix.conjTranspose_conjTranspose]
    have h1 : Wᴴ * (W * V * Wᴴ * (W * X * Wᴴ) * (W * V * Wᴴ)ᴴ) * W =
        (Wᴴ * W) * V * (Wᴴ * W) * X * (Wᴴ * W) * Vᴴ * (Wᴴ * W) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [h1, hW2]
    simp

/-- If a unitary `V` maps `|u₁⟩⟨u₁| ↦ |v₁⟩⟨v₁|` and `|u₂⟩⟨u₂| ↦ |v₂⟩⟨v₂|` for ONBs `{u₁, u₂}`
and `{v₁, v₂}`, then up to a global phase `V` equals `|v₁⟩⟨u₁| + α |v₂⟩⟨u₂|` for some unit `α`. -/
private theorem unitary_of_maps_onb {V : Matrix Bool Bool ℂ}
    (hV : V ∈ Matrix.unitaryGroup Bool ℂ)
    {u₁ u₂ v₁ v₂ : EuclideanSpace ℂ Bool}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (huo : inner ℂ u₁ u₂ = 0)
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (hvo : inner ℂ v₁ v₂ = 0)
    (hm1 : V * Cslib.Quantum.pureState u₁ * Vᴴ = Cslib.Quantum.pureState v₁)
    (hm2 : V * Cslib.Quantum.pureState u₂ * Vᴴ = Cslib.Quantum.pureState v₂) :
    ∃ α : ℂ, ‖α‖ = 1 ∧
      ∃ (V' : Matrix Bool Bool ℂ) (hV' : V' ∈ Matrix.unitaryGroup Bool ℂ),
        V' = ketBra v₁ u₁ + α • ketBra v₂ u₂ ∧
        QuantumChannel.ofUnitary V hV = QuantumChannel.ofUnitary V' hV' := by
  have h1 : inner ℂ v₂ (V.toEuclideanLin u₁) = 0 := by
    have htr := congrArg (fun M : Matrix Bool Bool ℂ ↦ (M * Cslib.Quantum.pureState v₂).trace) hm1
    rw [← Cslib.Quantum.densityConj_apply, Cslib.Quantum.densityConj_pureState,
      trace_pureState_mul_pureState, trace_pureState_mul_pureState, hvo] at htr
    simp only [norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero] at htr
    have h0 : ‖inner ℂ (V.toEuclideanLin u₁) v₂‖ ^ 2 = 0 := Complex.ofReal_injective htr
    have hn0 : inner ℂ (V.toEuclideanLin u₁) v₂ = 0 := norm_eq_zero.mp (by nlinarith)
    rw [← inner_conj_symm, hn0, map_zero]
  have h2 : inner ℂ v₁ (V.toEuclideanLin u₂) = 0 := by
    have htr := congrArg (fun M : Matrix Bool Bool ℂ ↦ (M * Cslib.Quantum.pureState v₁).trace) hm2
    have hvo' : inner ℂ v₂ v₁ = 0 := by rw [← inner_conj_symm, hvo, map_zero]
    rw [← Cslib.Quantum.densityConj_apply, Cslib.Quantum.densityConj_pureState,
      trace_pureState_mul_pureState, trace_pureState_mul_pureState, hvo'] at htr
    simp only [norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero] at htr
    have h0 : ‖inner ℂ (V.toEuclideanLin u₂) v₁‖ ^ 2 = 0 := Complex.ofReal_injective htr
    have hn0 : inner ℂ (V.toEuclideanLin u₂) v₁ = 0 := norm_eq_zero.mp (by nlinarith)
    rw [← inner_conj_symm, hn0, map_zero]
  let c₁ : ℂ := inner ℂ v₁ (V.toEuclideanLin u₁)
  let c₂ : ℂ := inner ℂ v₂ (V.toEuclideanLin u₂)
  have hc1_norm : ‖c₁‖ = 1 := by
    have htr := congrArg (fun M : Matrix Bool Bool ℂ ↦ (M * Cslib.Quantum.pureState v₁).trace) hm1
    rw [← Cslib.Quantum.densityConj_apply, Cslib.Quantum.densityConj_pureState,
      trace_pureState_mul_pureState, trace_pureState_mul_pureState,
      inner_self_eq_norm_sq_to_K, hv₁] at htr
    have hsq : ‖inner ℂ (V.toEuclideanLin u₁) v₁‖ ^ 2 = 1 := by
      simpa only [map_one, one_pow, norm_one] using Complex.ofReal_injective htr
    have hc : ‖c₁‖ = ‖inner ℂ (V.toEuclideanLin u₁) v₁‖ := by
      dsimp only [c₁]
      rw [← inner_conj_symm, Complex.norm_conj]
    rw [← hc] at hsq
    nlinarith [norm_nonneg c₁]
  have hc2_norm : ‖c₂‖ = 1 := by
    have htr := congrArg (fun M : Matrix Bool Bool ℂ ↦ (M * Cslib.Quantum.pureState v₂).trace) hm2
    rw [← Cslib.Quantum.densityConj_apply, Cslib.Quantum.densityConj_pureState,
      trace_pureState_mul_pureState, trace_pureState_mul_pureState,
      inner_self_eq_norm_sq_to_K, hv₂] at htr
    have hsq : ‖inner ℂ (V.toEuclideanLin u₂) v₂‖ ^ 2 = 1 := by
      simpa only [map_one, one_pow, norm_one] using Complex.ofReal_injective htr
    have hc : ‖c₂‖ = ‖inner ℂ (V.toEuclideanLin u₂) v₂‖ := by
      dsimp only [c₂]
      rw [← inner_conj_symm, Complex.norm_conj]
    rw [← hc] at hsq
    nlinarith [norm_nonneg c₂]
  have hVu1 : V.toEuclideanLin u₁ = c₁ • v₁ := by
    have hexp := qubit_vector_expand hv₁ hv₂ hvo (V.toEuclideanLin u₁)
    rw [h1, zero_smul, add_zero] at hexp
    exact hexp
  have hVu2 : V.toEuclideanLin u₂ = c₂ • v₂ := by
    have hexp := qubit_vector_expand hv₁ hv₂ hvo (V.toEuclideanLin u₂)
    rw [h2, zero_smul, zero_add] at hexp
    exact hexp
  have hV_eq : V = c₁ • ketBra v₁ u₁ + c₂ • ketBra v₂ u₂ := by
    have hu11 : inner ℂ u₁ u₁ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu₁]; norm_num
    have hu22 : inner ℂ u₂ u₂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu₂]; norm_num
    have huo' : inner ℂ u₂ u₁ = 0 := by rw [← inner_conj_symm, huo, map_zero]
    have hcomp := pureState_add_orth_eq_one hu₁ hu₂ huo
    have hact (x : EuclideanSpace ℂ Bool) :
        V *ᵥ x.ofLp = (c₁ • ketBra v₁ u₁ + c₂ • ketBra v₂ u₂) *ᵥ x.ofLp := by
      have hx := qubit_vector_expand hu₁ hu₂ huo x
      have hx' : x.ofLp = inner ℂ u₁ x • u₁.ofLp + inner ℂ u₂ x • u₂.ofLp :=
        congrArg WithLp.ofLp hx
      have hV1 : V *ᵥ u₁.ofLp = c₁ • v₁.ofLp := congrArg WithLp.ofLp hVu1
      have hV2 : V *ᵥ u₂.ofLp = c₂ • v₂.ofLp := congrArg WithLp.ofLp hVu2
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, ketBra_mulVec, ketBra_mulVec]
      conv_lhs => rw [hx', Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hV1, hV2]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    ext i j
    have h := congrFun (hact (WithLp.toLp 2 (Pi.single j (1 : ℂ)))) i
    simpa [Matrix.mulVec_single_one] using h
  let α : ℂ := star c₁ * c₂
  have hα_norm : ‖α‖ = 1 := by simp [α, hc1_norm, hc2_norm]
  have hstar_c1_norm : ‖star c₁‖ = 1 := by simp [hc1_norm]
  have hc1_inv : star c₁ * c₁ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hc1_norm]; norm_num
  let V' : Matrix Bool Bool ℂ := star c₁ • V
  have hV'_eq : V' = ketBra v₁ u₁ + α • ketBra v₂ u₂ := by
    dsimp only [V']
    rw [hV_eq, smul_add, smul_smul, smul_smul, hc1_inv, one_smul]
  have hV'_mem : V' ∈ Matrix.unitaryGroup Bool ℂ := by
    have hcc : star c₁ * star (star c₁) = 1 := by rw [star_star, hc1_inv]
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    dsimp only [V']
    rw [Matrix.conjTranspose_smul, smul_mul_smul_comm, hcc, one_smul]
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
  refine ⟨α, hα_norm, V', hV'_mem, hV'_eq, ?_⟩
  exact (QuantumChannel.ofUnitary_smul_phase hV hstar_c1_norm).symm

/-- Solving the Hadamard phase equation `|1 + 2 e^{iθ} - e^{2iθ}| = 2 √2` (`main.tex:588-590`)
for a unit complex number `α`: `‖α‖ = 1` and `‖((1 + i) / 4) (α² + 2 α - 1)‖ = 1` imply
`α = i` or `α = -i`. -/
private theorem hadamard_phase_eq {α : ℂ} (hα : ‖α‖ = 1)
    (heq : ‖((1 + Complex.I) / 4 : ℂ) * (α ^ 2 + 2 * α - 1)‖ = 1) :
    α = Complex.I ∨ α = -Complex.I := by
  have hα_inv : α * star α = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hα]; norm_num
  have hfact : α ^ 2 + 2 * α - 1 = α * ((2 : ℂ) + (2 * α.im : ℂ) * Complex.I) := by
    have hdiff : α - star α = (2 * α.im : ℂ) * Complex.I := by
      rw [Complex.star_def]
      apply Complex.ext <;> simp
      ring
    calc
      α ^ 2 + 2 * α - 1 = α ^ 2 + 2 * α - α * star α := by rw [hα_inv]
      _ = α * (2 + (α - star α)) := by ring
      _ = α * ((2 : ℂ) + (2 * α.im : ℂ) * Complex.I) := by rw [hdiff]
  have hnorm_fac : ‖((1 + Complex.I) / 4 : ℂ)‖ ^ 2 = 1 / 8 := by
    rw [Complex.sq_norm, map_div₀, Complex.normSq_apply, Complex.normSq_ofNat]
    norm_num
  have hnorm_rhs : ‖(2 : ℂ) + (2 * α.im : ℂ) * Complex.I‖ ^ 2 = 4 + 4 * α.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add]
    ring
  have hsq : (1 / 8 : ℝ) * (4 + 4 * α.im ^ 2) = 1 := by
    have h1 := congrArg (fun x : ℝ ↦ x ^ 2) heq
    rw [hfact, norm_mul, norm_mul, hα, one_mul, mul_pow, hnorm_fac, hnorm_rhs, one_pow] at h1
    exact h1
  have him_sq : α.im ^ 2 = 1 := by linarith
  have hnorm_sq : α.re ^ 2 + α.im ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ ↦ x ^ 2) hα
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at h
    linarith
  have hre0 : α.re = 0 := by nlinarith
  have him_cases : α.im = 1 ∨ α.im = -1 := by
    have : (α.im - 1) * (α.im + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases him_cases with h | h
  · left; exact Complex.ext (by simp [hre0]) (by simp [h])
  · right; exact Complex.ext (by simp [hre0]) (by simp [h])

private theorem hadamard_overlap_formula (α : ℂ) :
    inner ℂ ketPlus
      (((ketBra ketMinusI ketPlusI + α • ketBra ketPlusI ketMinusI) * sGate *
        (ketBra ketMinusI ketPlusI + α • ketBra ketPlusI ketMinusI)).toEuclideanLin ketPlus) =
      ((1 + Complex.I) / 4 : ℂ) * (α ^ 2 + 2 * α - 1) := by
  rw [inner_eq_star_dotProduct]
  change star ketPlus.ofLp ⬝ᵥ
    (((ketBra ketMinusI ketPlusI + α • ketBra ketPlusI ketMinusI) * sGate *
      (ketBra ketMinusI ketPlusI + α • ketBra ketPlusI ketMinusI)) *ᵥ ketPlus.ofLp) = _
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, ketBra_apply, ketPlus_apply, ketPlusI, ketMinusI,
    sGate_apply, Pi.star_apply, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
    Bool.true_eq_false, one_mul, mul_zero, add_zero, zero_add, star_mul',
    Complex.star_def, map_neg, map_one, Complex.conj_I, Complex.conj_ofReal]
  have hpow6 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 = (8 : ℂ)⁻¹ := by
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) ^ 3 := by ring
      _ = ((2 : ℂ)⁻¹) ^ 3 := by rw [inv_sqrt2_pow2]
      _ = (8 : ℂ)⁻¹ := by norm_num
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    calc
      Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  have hI5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, hI4, one_mul]
  ring_nf
  simp only [hpow6, Complex.I_sq, hI3, hI4, hI5]
  ring

private theorem ketBra_hadamard_posI :
    ketBra ketMinusI ketPlusI + Complex.I • ketBra ketPlusI ketMinusI =
      (-((1 + Complex.I) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) • (xGate * hGate * xGate) := by
  ext a b
  cases a <;> cases b <;>
    simp [Cslib.Quantum.Gate.hadamardMatrix, Cslib.Quantum.pauliX_apply,
      Matrix.mul_apply, ketBra_apply, ketPlusI, ketMinusI] <;>
    ring_nf <;>
    simp [inv_sqrt2_c_sq, Complex.I_sq] <;>
    ring

private theorem ketBra_hadamard_negI :
    ketBra ketMinusI ketPlusI + (-Complex.I) • ketBra ketPlusI ketMinusI =
      ((1 - Complex.I) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • hGate := by
  ext a b
  cases a <;> cases b <;>
    simp [Cslib.Quantum.Gate.hadamardMatrix, ketBra_apply, ketPlusI, ketMinusI] <;>
    ring_nf <;>
    simp [inv_sqrt2_c_sq, Complex.I_sq] <;>
    ring

end UnivHelpers

/-! ### Theorem 5 (`th:universal`) and completeness -/

section UniversalMain

/-- Step 2–3 of Theorem 5 (`main.tex:574-593`): given a model whose `{s, s⁻¹}` submodel is already
self-tested in unitary frame `U₀`, the Hadamard sequences `[.s, .h, .s]`, `[.sInv, .h, .s]`,
`[.h, .h]`, and `[.h, .s, .h]` pin `Λ_h` and produce a gauge `(U, conj)` resolving `S, S†, H, ρ, M`.
-/
private theorem selftest_hadamard_gauge
    (model : QuantumModel UnivGateLabel Outcome Bool)
    (U₀ : Matrix Bool Bool ℂ) (hU₀ : U₀ ∈ Matrix.unitaryGroup Bool ℂ)
    (hUs_eq : model.channel .s = QuantumChannel.ofUnitary (U₀ * sGate * U₀ᴴ)
      (unitaryGroup_conj hU₀ sGate_mem_unitaryGroup))
    (hUsi_eq : model.channel .sInv = QuantumChannel.ofUnitary (U₀ * sGateᴴ * U₀ᴴ)
      (unitaryGroup_conj hU₀ (unitaryGroup_conjTranspose sGate_mem_unitaryGroup)))
    (hρ₀ : model.state = U₀ * projPlus * U₀ᴴ)
    (hMp₀ : model.povm.effect .plus = U₀ * projPlus * U₀ᴴ)
    (hMm₀ : model.povm.effect .minus = U₀ * projMinus * U₀ᴴ)
    (hshs : model.outcomeProb [.s, .h, .s] .plus = 1)
    (hsihs : model.outcomeProb [.sInv, .h, .s] .minus = 1)
    (hhh : model.outcomeProb [.h, .h] .plus = 1)
    (hhsh : model.outcomeProb [.h, .s, .h] .plus = 1) :
    ∃ (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ) (conj : Bool),
      model.channel .s = QuantumChannel.ofUnitary (U * optConj conj sGate * Uᴴ)
        (unitaryGroup_conj_optConj hU sGate_mem_unitaryGroup conj) ∧
      model.channel .sInv = QuantumChannel.ofUnitary (U * optConj conj sGateᴴ * Uᴴ)
        (unitaryGroup_conj_optConj hU (unitaryGroup_conjTranspose sGate_mem_unitaryGroup) conj) ∧
      model.channel .h = QuantumChannel.ofUnitary (U * hGate * Uᴴ)
        (unitaryGroup_conj hU Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup) ∧
      model.state = U * projPlus * Uᴴ ∧
      model.povm.effect .plus = U * projPlus * Uᴴ ∧
      model.povm.effect .minus = U * projMinus * Uᴴ := by
  have hU₀1 : U₀ * U₀ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU₀
  have hU₀2 : U₀ᴴ * U₀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU₀
  let ΛH : QuantumChannel Bool :=
    conjChannel U₀ᴴ (unitaryGroup_conjTranspose hU₀) (model.channel .h)
  have hconj_trace (σ : Matrix Bool Bool ℂ) (P : Matrix Bool Bool ℂ) :
      ((U₀ * P * U₀ᴴ) * (U₀ * σ * U₀ᴴ)).trace.re = (P * σ).trace.re := by
    have hmul : (U₀ * P * U₀ᴴ) * (U₀ * σ * U₀ᴴ) = U₀ * (P * σ) * U₀ᴴ := by
      calc
        (U₀ * P * U₀ᴴ) * (U₀ * σ * U₀ᴴ)
            = U₀ * P * (U₀ᴴ * U₀) * σ * U₀ᴴ := by simp only [Matrix.mul_assoc]
        _ = U₀ * (P * σ) * U₀ᴴ := by rw [hU₀2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_cycle, hU₀2, Matrix.one_mul]
  have hS_conj_step (σ : Matrix Bool Bool ℂ) :
      model.channel .s (U₀ * σ * U₀ᴴ) = U₀ * (sGate * σ * sGateᴴ) * U₀ᴴ := by
    have h1 : (U₀ * sGate * U₀ᴴ) * (U₀ * σ * U₀ᴴ) * (U₀ * sGate * U₀ᴴ)ᴴ =
        U₀ * sGate * (U₀ᴴ * U₀) * σ * (U₀ᴴ * U₀) * sGateᴴ * U₀ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hUs_eq, QuantumChannel.ofUnitary_apply, h1, hU₀2]
    simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hSi_conj_step (σ : Matrix Bool Bool ℂ) :
      model.channel .sInv (U₀ * σ * U₀ᴴ) = U₀ * (sGateᴴ * σ * sGate) * U₀ᴴ := by
    have h1 : (U₀ * sGateᴴ * U₀ᴴ) * (U₀ * σ * U₀ᴴ) * (U₀ * sGateᴴ * U₀ᴴ)ᴴ =
        U₀ * sGateᴴ * (U₀ᴴ * U₀) * σ * (U₀ᴴ * U₀) * sGate * U₀ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hUsi_eq, QuantumChannel.ofUnitary_apply, h1, hU₀2]
    simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hH_conj_step (σ : Matrix Bool Bool ℂ) :
      model.channel .h (U₀ * σ * U₀ᴴ) = U₀ * ΛH σ * U₀ᴴ := by
    rw [conjChannel_apply, Matrix.conjTranspose_conjTranspose]
    calc
      model.channel .h (U₀ * σ * U₀ᴴ)
          = (U₀ * U₀ᴴ) * model.channel .h (U₀ * σ * U₀ᴴ) * (U₀ * U₀ᴴ) := by
            rw [hU₀1, Matrix.one_mul, Matrix.mul_one]
      _ = U₀ * (U₀ᴴ * model.channel .h (U₀ * σ * U₀ᴴ) * U₀) * U₀ᴴ := by
            simp only [Matrix.mul_assoc]
  have hΛH_pI : ΛH (Cslib.Quantum.pureState ketPlusI) = Cslib.Quantum.pureState ketMinusI := by
    rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_triple] at hshs
    rw [hρ₀, hMp₀, hS_conj_step, sGate_conj_projPlus, hH_conj_step, hS_conj_step,
      hconj_trace, trace_mul_conj, sGateDag_conj_projPlus] at hshs
    exact densityMatrix_eq_pureState_of_trace_eq_one
      (ΛH.map_isDensityMatrix (Cslib.Quantum.isDensityMatrix_pureState norm_ketPlusI))
      norm_ketMinusI hshs
  have hΛH_mI : ΛH (Cslib.Quantum.pureState ketMinusI) = Cslib.Quantum.pureState ketPlusI := by
    rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_triple] at hsihs
    rw [hρ₀, hMm₀, hSi_conj_step, sGateDag_conj_projPlus, hH_conj_step, hS_conj_step,
      hconj_trace, trace_mul_conj, sGateDag_conj_projMinus] at hsihs
    exact densityMatrix_eq_pureState_of_trace_eq_one
      (ΛH.map_isDensityMatrix (Cslib.Quantum.isDensityMatrix_pureState norm_ketMinusI))
      norm_ketPlusI hsihs
  have hΛH_hh : ΛH (ΛH (Cslib.Quantum.pureState ketPlus)) = Cslib.Quantum.pureState ketPlus := by
    rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_pair] at hhh
    rw [hρ₀, hMp₀, hH_conj_step, hH_conj_step, hconj_trace, Matrix.trace_mul_comm,
      projPlus_eq_pureState] at hhh
    exact densityMatrix_eq_pureState_of_trace_eq_one
      (ΛH.map_isDensityMatrix (ΛH.map_isDensityMatrix
        (Cslib.Quantum.isDensityMatrix_pureState norm_ketPlus)))
      norm_ketPlus hhh
  obtain ⟨θH, hθH, hΛH_pure⟩ := double_channel_purity ΛH norm_ketPlus norm_ketPlus hΛH_hh
  have hinner_p_pI : ‖inner ℂ ketPlus ketPlusI‖ ^ 2 = 1 / 2 := by
    have hval : inner ℂ ketPlus ketPlusI = (1 + Complex.I) / 2 := by
      rw [inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool]
      simp only [ketPlus_apply, ketPlusI, WithLp.ofLp_toLp, Pi.star_apply, ↓reduceIte,
        Bool.false_eq_true, one_mul, Complex.star_def, Complex.conj_ofReal]
      calc
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) +
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
            = (1 + Complex.I) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by
              ring
        _ = (1 + Complex.I) / 2 := by rw [inv_sqrt2_sq]; ring
    rw [hval, Complex.sq_norm, map_div₀, Complex.normSq_apply, Complex.normSq_ofNat]
    norm_num
  have h0_pI : 0 < ‖inner ℂ ketPlus ketPlusI‖ := by
    nlinarith [norm_nonneg (inner ℂ ketPlus ketPlusI)]
  have h1_pI : ‖inner ℂ ketPlus ketPlusI‖ < 1 := by
    nlinarith [norm_nonneg (inner ℂ ketPlus ketPlusI)]
  have hinner_mI_pI : inner ℂ ketMinusI ketPlusI = 0 := by
    rw [← inner_conj_symm, inner_ketPlusI_ketMinusI, map_zero]
  obtain ⟨VH₀, hVH₀, hΛH_unit⟩ := unitarity_of_maps_onb_and_pure ΛH
    norm_ketPlusI norm_ketMinusI inner_ketPlusI_ketMinusI
    norm_ketMinusI norm_ketPlusI hinner_mI_pI
    norm_ketPlus hθH h0_pI h1_pI hΛH_pI hΛH_mI hΛH_pure
  obtain ⟨α, hα_norm, VH, hVH, hVH_eq, hVH_chan⟩ := unitary_of_maps_onb hVH₀
    norm_ketPlusI norm_ketMinusI inner_ketPlusI_ketMinusI
    norm_ketMinusI norm_ketPlusI hinner_mI_pI
    (by rw [← hΛH_pI, hΛH_unit, QuantumChannel.ofUnitary_apply])
    (by rw [← hΛH_mI, hΛH_unit, QuantumChannel.ofUnitary_apply])
  have hΛH_VH : ΛH = QuantumChannel.ofUnitary VH hVH := hΛH_unit.trans hVH_chan
  have hα_cases : α = Complex.I ∨ α = -Complex.I := by
    rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_triple] at hhsh
    rw [hρ₀, hMp₀, hH_conj_step, hS_conj_step, hH_conj_step, hconj_trace, hΛH_VH,
      QuantumChannel.ofUnitary_apply, QuantumChannel.ofUnitary_apply] at hhsh
    have hprod :
        VH * (sGate * (VH * projPlus * VHᴴ) * sGateᴴ) * VHᴴ =
          Cslib.Quantum.pureState ((VH * sGate * VH).toEuclideanLin ketPlus) := by
      rw [← Cslib.Quantum.densityConj_pureState, Cslib.Quantum.densityConj_apply,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, projPlus_eq_pureState]
      simp only [Matrix.mul_assoc]
    rw [hprod, projPlus_eq_pureState, trace_pureState_mul_pureState, Complex.ofReal_re] at hhsh
    have hnorm1 : ‖inner ℂ ketPlus ((VH * sGate * VH).toEuclideanLin ketPlus)‖ = 1 := by
      nlinarith [norm_nonneg (inner ℂ ketPlus ((VH * sGate * VH).toEuclideanLin ketPlus))]
    have hcomp :
        inner ℂ ketPlus ((VH * sGate * VH).toEuclideanLin ketPlus) =
          ((1 + Complex.I) / 4 : ℂ) * (α ^ 2 + 2 * α - 1) := by
      rw [hVH_eq]; exact hadamard_overlap_formula α
    rw [hcomp] at hnorm1
    exact hadamard_phase_eq hα_norm hnorm1
  have hs2_norm : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rcases hα_cases with rfl | rfl
  · -- Branch `α = i`: `VH = -((1 + i) / √2) (X H X)`, set `U := U₀ * X`, `conj := true`.
    let cH : ℂ := -((1 + Complex.I) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
    have hcH_norm : ‖cH‖ = 1 := by
      have h1I : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
      have hsq : ‖cH‖ ^ 2 = 1 := by
        dsimp only [cH]
        rw [norm_neg, norm_mul, mul_pow, h1I, hs2_norm]
        norm_num
      nlinarith [norm_nonneg cH]
    have hVH_xHx : VH = cH • (xGate * hGate * xGate) := hVH_eq.trans ketBra_hadamard_posI
    let U : Matrix Bool Bool ℂ := U₀ * xGate
    have hU : U ∈ Matrix.unitaryGroup Bool ℂ :=
      unitaryGroup_mul hU₀ Cslib.Quantum.pauliX_mem_unitaryGroup
    have hX_herm : xGateᴴ = xGate := Cslib.Quantum.pauliX_isHermitian.eq
    have hU_conj (A : Matrix Bool Bool ℂ) : U * A * Uᴴ = U₀ * (xGate * A * xGateᴴ) * U₀ᴴ := by
      simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hch_s : model.channel .s = QuantumChannel.ofUnitary (U * optConj true sGate * Uᴴ)
        (unitaryGroup_conj_optConj hU sGate_mem_unitaryGroup true) := by
      rw [hUs_eq]
      have hmat : U₀ * sGate * U₀ᴴ = Complex.I • (U * optConj true sGate * Uᴴ) := by
        rw [hU_conj, optConj_true]
        have hdirect : sGate = Complex.I • (xGate * matConj sGate * xGateᴴ) := by
          ext a b
          cases a <;> cases b <;>
            simp [Cslib.Quantum.pauliX_apply, Matrix.mul_apply,
              Matrix.conjTranspose_apply, matConj_apply]
        conv_lhs => rw [hdirect]
        simp only [Matrix.mul_smul, Matrix.smul_mul]
      exact (QuantumChannel.ofUnitary_congr hmat).trans
        (QuantumChannel.ofUnitary_smul_phase (c := Complex.I)
          (unitaryGroup_conj_optConj hU sGate_mem_unitaryGroup true) Complex.norm_I)
    have hch_si : model.channel .sInv = QuantumChannel.ofUnitary (U * optConj true sGateᴴ * Uᴴ)
        (unitaryGroup_conj_optConj hU
          (unitaryGroup_conjTranspose sGate_mem_unitaryGroup) true) := by
      rw [hUsi_eq]
      have hmat : U₀ * sGateᴴ * U₀ᴴ = (-Complex.I) • (U * optConj true sGateᴴ * Uᴴ) := by
        rw [hU_conj, optConj_true]
        have hdirect : sGateᴴ = (-Complex.I) • (xGate * matConj sGateᴴ * xGateᴴ) := by
          ext a b
          cases a <;> cases b <;>
            simp [Cslib.Quantum.pauliX_apply, Matrix.mul_apply,
              Matrix.conjTranspose_apply, matConj_apply]
        conv_lhs => rw [hdirect]
        simp only [Matrix.mul_smul, Matrix.smul_mul]
      exact (QuantumChannel.ofUnitary_congr hmat).trans
        (QuantumChannel.ofUnitary_smul_phase (c := -Complex.I)
          (unitaryGroup_conj_optConj hU (unitaryGroup_conjTranspose sGate_mem_unitaryGroup) true)
          (by simp))
    have hch_h : model.channel .h = QuantumChannel.ofUnitary (U * hGate * Uᴴ)
        (unitaryGroup_conj hU Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup) := by
      have hXHX_unit : xGate * hGate * xGate ∈ Matrix.unitaryGroup Bool ℂ :=
        unitaryGroup_mul
          (unitaryGroup_mul Cslib.Quantum.pauliX_mem_unitaryGroup
            Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup)
          Cslib.Quantum.pauliX_mem_unitaryGroup
      have hΛH_eq : ΛH = QuantumChannel.ofUnitary (xGate * hGate * xGate) hXHX_unit := by
        rw [hΛH_VH]
        exact (QuantumChannel.ofUnitary_congr hVH_xHx).trans
          (QuantumChannel.ofUnitary_smul_phase hXHX_unit hcH_norm)
      have hmodel_h := (conjChannel_ofUnitary_iff U₀ hU₀ (model.channel .h)
        (xGate * hGate * xGate) hXHX_unit).mp hΛH_eq
      rw [hmodel_h]
      exact QuantumChannel.ofUnitary_congr (by rw [hU_conj, hX_herm])
    have hρ_eq : model.state = U * projPlus * Uᴴ := by
      rw [hρ₀, hU_conj, xGate_conj_projPlus]
    have hMp_eq : model.povm.effect .plus = U * projPlus * Uᴴ := by
      rw [hMp₀, hU_conj, xGate_conj_projPlus]
    have hMm_eq : model.povm.effect .minus = U * projMinus * Uᴴ := by
      rw [hMm₀, hU_conj, xGate_conj_projMinus]
    exact ⟨U, hU, true, hch_s, hch_si, hch_h, hρ_eq, hMp_eq, hMm_eq⟩
  · -- Branch `α = -i`: `VH = ((1 - i) / √2) H`, keep `U := U₀`, `conj := false`.
    let cH : ℂ := (1 - Complex.I) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    have hcH_norm : ‖cH‖ = 1 := by
      have h1I : ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
      have hsq : ‖cH‖ ^ 2 = 1 := by
        dsimp only [cH]
        rw [norm_mul, mul_pow, h1I, hs2_norm]
        norm_num
      nlinarith [norm_nonneg cH]
    have hVH_H : VH = cH • hGate := hVH_eq.trans ketBra_hadamard_negI
    have hΛH_eq : ΛH = QuantumChannel.ofUnitary hGate
        Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup := by
      rw [hΛH_VH]
      exact (QuantumChannel.ofUnitary_congr hVH_H).trans
        (QuantumChannel.ofUnitary_smul_phase
          Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup hcH_norm)
    have hch_h := (conjChannel_ofUnitary_iff U₀ hU₀ (model.channel .h) hGate
      Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup).mp hΛH_eq
    exact ⟨U₀, hU₀, false,
      hUs_eq.trans (QuantumChannel.ofUnitary_congr (by simp [optConj_false])),
      hUsi_eq.trans (QuantumChannel.ofUnitary_congr (by simp [optConj_false])),
      hch_h, hρ₀, hMp₀, hMm₀⟩

/-- Step 4 of Theorem 5 (`main.tex:595-606`): once `(S, S†, H, ρ, M)` are resolved in gauge
`(U, conj)`, the three `T`-gate sequences `[.h, .t, .h]`, `[.s, .s, .h, .t, .h]`, and `[.t, .t, .s]`
identify `Λ_t` as `U T^{(*)} U†` or `U Z T^{(*)} U†`. -/
private theorem selftest_tGate_from_gauge
    (model : QuantumModel UnivGateLabel Outcome Bool)
    (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ) (conj : Bool)
    (hch_s : model.channel .s = QuantumChannel.ofUnitary (U * optConj conj sGate * Uᴴ)
      (unitaryGroup_conj_optConj hU sGate_mem_unitaryGroup conj))
    (hch_h : model.channel .h = QuantumChannel.ofUnitary (U * hGate * Uᴴ)
      (unitaryGroup_conj hU Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup))
    (hρ : model.state = U * projPlus * Uᴴ)
    (hMp : model.povm.effect .plus = U * projPlus * Uᴴ)
    (hMm : model.povm.effect .minus = U * projMinus * Uᴴ)
    (hhth : model.outcomeProb [.h, .t, .h] .plus = 1)
    (hsshth : model.outcomeProb [.s, .s, .h, .t, .h] .minus = 1)
    (htts : model.outcomeProb [.t, .t, .s] .minus = 1) :
    ∃ (VT : Matrix Bool Bool ℂ) (hVT : VT ∈ Matrix.unitaryGroup Bool ℂ),
      model.channel .t = QuantumChannel.ofUnitary (U * VT * Uᴴ) (unitaryGroup_conj hU hVT) ∧
      (VT = optConj conj tGate ∨ VT = zGate * optConj conj tGate) := by
  have hU1 : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hU2 : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  let Sc : Matrix Bool Bool ℂ := optConj conj sGate
  have hSc_unit : Sc ∈ Matrix.unitaryGroup Bool ℂ :=
    optConj_mem_unitaryGroup sGate_mem_unitaryGroup conj
  let ΛT : QuantumChannel Bool :=
    conjChannel Uᴴ (unitaryGroup_conjTranspose hU) (model.channel .t)
  have hconj_trace' (σ : Matrix Bool Bool ℂ) (P : Matrix Bool Bool ℂ) :
      ((U * P * Uᴴ) * (U * σ * Uᴴ)).trace.re = (P * σ).trace.re := by
    have hmul : (U * P * Uᴴ) * (U * σ * Uᴴ) = U * (P * σ) * Uᴴ := by
      calc
        (U * P * Uᴴ) * (U * σ * Uᴴ)
            = U * P * (Uᴴ * U) * σ * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (P * σ) * Uᴴ := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_cycle, hU2, Matrix.one_mul]
  have hS_step (σ : Matrix Bool Bool ℂ) :
      model.channel .s (U * σ * Uᴴ) = U * (Sc * σ * Scᴴ) * Uᴴ := by
    have h1 : (U * Sc * Uᴴ) * (U * σ * Uᴴ) * (U * Sc * Uᴴ)ᴴ =
        U * Sc * (Uᴴ * U) * σ * (Uᴴ * U) * Scᴴ * Uᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hch_s, QuantumChannel.ofUnitary_apply, h1, hU2]
    simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hH_step (σ : Matrix Bool Bool ℂ) :
      model.channel .h (U * σ * Uᴴ) = U * (hGate * σ * hGateᴴ) * Uᴴ := by
    have h1 : (U * hGate * Uᴴ) * (U * σ * Uᴴ) * (U * hGate * Uᴴ)ᴴ =
        U * hGate * (Uᴴ * U) * σ * (Uᴴ * U) * hGateᴴ * Uᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hch_h, QuantumChannel.ofUnitary_apply, h1, hU2]
    simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hT_step (σ : Matrix Bool Bool ℂ) :
      model.channel .t (U * σ * Uᴴ) = U * ΛT σ * Uᴴ := by
    rw [conjChannel_apply, Matrix.conjTranspose_conjTranspose]
    calc
      model.channel .t (U * σ * Uᴴ)
          = (U * Uᴴ) * model.channel .t (U * σ * Uᴴ) * (U * Uᴴ) := by
            rw [hU1, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * model.channel .t (U * σ * Uᴴ) * U) * Uᴴ := by simp only [Matrix.mul_assoc]
  have hH_herm : hGateᴴ = hGate := Cslib.Quantum.Gate.star_hadamardMatrix
  have hΛT_ket0 : ΛT (Cslib.Quantum.pureState ket0) = Cslib.Quantum.pureState ket0 := by
    rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_triple] at hhth
    rw [hρ, hMp, hH_step, hGate_conj_projPlus, hT_step, hH_step, hconj_trace', trace_mul_conj]
      at hhth
    have hconj0 : hGateᴴ * projPlus * hGate = Cslib.Quantum.pureState ket0 := by
      simpa only [hH_herm] using hGate_conj_projPlus
    rw [hconj0] at hhth
    exact densityMatrix_eq_pureState_of_trace_eq_one
      (ΛT.map_isDensityMatrix (Cslib.Quantum.isDensityMatrix_pureState norm_ket0))
      norm_ket0 hhth
  have hΛT_ket1 : ΛT (Cslib.Quantum.pureState ket1) = Cslib.Quantum.pureState ket1 := by
    rw [QuantumModel.outcomeProb_eq, applySequence_five] at hsshth
    have hSc2 : Sc * (Sc * projPlus * Scᴴ) * Scᴴ = projMinus := by
      have : Sc * (Sc * projPlus * Scᴴ) * Scᴴ = (Sc * Sc) * projPlus * (Sc * Sc)ᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [this, optConj_sGate_sq, zGate_conj_projPlus]
    rw [hρ, hMm, hS_step, hS_step, hSc2, hH_step, hGate_conj_projMinus, hT_step, hH_step,
      hconj_trace', trace_mul_conj] at hsshth
    have hconj1 : hGateᴴ * projMinus * hGate = Cslib.Quantum.pureState ket1 := by
      simpa only [hH_herm] using hGate_conj_projMinus
    rw [hconj1] at hsshth
    exact densityMatrix_eq_pureState_of_trace_eq_one
      (ΛT.map_isDensityMatrix (Cslib.Quantum.isDensityMatrix_pureState norm_ket1))
      norm_ket1 hsshth
  rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_triple] at htts
  rw [hρ, hMm, hT_step, hT_step, hS_step, hconj_trace'] at htts
  have hnorm_sc : ‖Scᴴ.toEuclideanLin ketMinus‖ = 1 := by
    have hdm := isDensityMatrix_projMinus.conj_unitary (unitaryGroup_conjTranspose hSc_unit)
    rw [projMinus_eq_pureState, ← Cslib.Quantum.densityConj_apply,
      Cslib.Quantum.densityConj_pureState] at hdm
    have htr := hdm.trace_eq_one
    rw [Cslib.Quantum.trace_pureState] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.ofReal_re, Complex.one_re] at hre
    nlinarith [norm_nonneg (Scᴴ.toEuclideanLin ketMinus)]
  have hΛT_double :
      ΛT (ΛT (Cslib.Quantum.pureState ketPlus)) =
        Cslib.Quantum.pureState (Scᴴ.toEuclideanLin ketMinus) := by
    have hrot : (projMinus * (Sc * ΛT (ΛT projPlus) * Scᴴ)).trace =
        (ΛT (ΛT projPlus) * Cslib.Quantum.pureState (Scᴴ.toEuclideanLin ketMinus)).trace := by
      rw [trace_mul_conj, ← Cslib.Quantum.densityConj_pureState, Cslib.Quantum.densityConj_apply,
        Matrix.conjTranspose_conjTranspose, ← projMinus_eq_pureState]
    have htts' := htts
    rw [hrot, projPlus_eq_pureState] at htts'
    exact densityMatrix_eq_pureState_of_trace_eq_one
      (ΛT.map_isDensityMatrix (ΛT.map_isDensityMatrix
        (Cslib.Quantum.isDensityMatrix_pureState norm_ketPlus)))
      hnorm_sc htts'
  obtain ⟨θT, hθT, hΛT_pure⟩ := double_channel_purity ΛT norm_ketPlus hnorm_sc hΛT_double
  have hinner_p_0 : ‖inner ℂ ketPlus ket0‖ ^ 2 = 1 / 2 := by
    have hval : inner ℂ ketPlus ket0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool]
      simp [ketPlus_apply, ket0]
    rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h0_0 : 0 < ‖inner ℂ ketPlus ket0‖ := by nlinarith [norm_nonneg (inner ℂ ketPlus ket0)]
  have h1_0 : ‖inner ℂ ketPlus ket0‖ < 1 := by nlinarith [norm_nonneg (inner ℂ ketPlus ket0)]
  obtain ⟨VT₀, hVT₀, hΛT_unit⟩ := unitarity_of_maps_onb_and_pure ΛT
    norm_ket0 norm_ket1 inner_ket0_ket1 norm_ket0 norm_ket1 inner_ket0_ket1
    norm_ketPlus hθT h0_0 h1_0 hΛT_ket0 hΛT_ket1 hΛT_pure
  obtain ⟨β, hβ_norm, VT, hVT, hVT_eq, hVT_chan⟩ := unitary_of_maps_onb hVT₀
    norm_ket0 norm_ket1 inner_ket0_ket1 norm_ket0 norm_ket1 inner_ket0_ket1
    (by rw [← QuantumChannel.ofUnitary_apply VT₀ hVT₀, ← hΛT_unit, hΛT_ket0])
    (by rw [← QuantumChannel.ofUnitary_apply VT₀ hVT₀, ← hΛT_unit, hΛT_ket1])
  have hΛT_VT : ΛT = QuantumChannel.ofUnitary VT hVT := hΛT_unit.trans hVT_chan
  have hVT_diag : VT = Matrix.diagonal (fun b : Bool ↦ if b then β else 1) := by
    rw [hVT_eq]
    ext a b
    cases a <;> cases b <;> simp [ketBra_apply, ket0, ket1]
  rw [hΛT_VT, QuantumChannel.ofUnitary_apply, QuantumChannel.ofUnitary_apply] at htts
  have hprodT :
      Sc * (VT * (VT * projPlus * VTᴴ) * VTᴴ) * Scᴴ =
        Cslib.Quantum.pureState ((Sc * VT * VT).toEuclideanLin ketPlus) := by
    rw [← Cslib.Quantum.densityConj_pureState, Cslib.Quantum.densityConj_apply,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, projPlus_eq_pureState]
    simp only [Matrix.mul_assoc]
  rw [hprodT, projMinus_eq_pureState, trace_pureState_mul_pureState, Complex.ofReal_re] at htts
  let s11 : ℂ := if conj then -Complex.I else Complex.I
  have hs11_norm : ‖s11‖ = 1 := by cases conj <;> simp [s11]
  have hoverlap :
      inner ℂ ketMinus ((Sc * VT * VT).toEuclideanLin ketPlus) = (1 - s11 * β ^ 2) / 2 := by
    rw [inner_eq_star_dotProduct]
    change star ketMinus.ofLp ⬝ᵥ ((Sc * VT * VT) *ᵥ ketPlus.ofLp) = _
    rw [hVT_diag]
    cases conj <;>
      simp only [Sc, s11, optConj_false, optConj_true, matConj_apply, dotProduct, Matrix.mulVec,
        Matrix.mul_apply, Matrix.diagonal_apply, ketMinus_apply, ketPlus_apply, sGate_apply,
        Pi.star_apply, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, neg_one_mul,
        Complex.star_def, map_zero, map_neg, Complex.conj_ofReal, Complex.conj_I, map_one] <;>
      ring_nf <;>
      simp only [inv_sqrt2_pow2] <;>
      ring
  have hw_eq : s11 * β ^ 2 = -1 := by
    let w : ℂ := s11 * β ^ 2
    have hw_norm : ‖w‖ = 1 := by simp [w, norm_pow, hs11_norm, hβ_norm]
    have hnorm1 : ‖(1 - w) / 2‖ ^ 2 = 1 := by
      rw [← hoverlap]
      exact htts
    have h1mw_sq : ‖1 - w‖ ^ 2 = 4 := by
      rw [norm_div, Complex.norm_ofNat, div_pow] at hnorm1
      linarith
    have hnorm_sq_w : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h := congrArg (fun x : ℝ ↦ x ^ 2) hw_norm
      rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at h
      linarith
    have hre_w : w.re = -1 := by
      rw [Complex.sq_norm, Complex.normSq_apply] at h1mw_sq
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
        zero_sub] at h1mw_sq
      nlinarith
    have him_w : w.im = 0 := by nlinarith
    change w = -1
    exact Complex.ext (by simpa using hre_w) (by simpa using him_w)
  have hVT_cases : VT = optConj conj tGate ∨ VT = zGate * optConj conj tGate := by
    have hT_sq : optConj conj tGate * optConj conj tGate = optConj conj sGate := by
      cases conj
      · simp only [optConj_false]; exact tGate_mul_tGate
      · simp only [optConj_true, ← matConj_mul, tGate_mul_tGate]
    let e₀ : ℂ := optConj conj tGate true true
    have he0_sq : e₀ ^ 2 = if conj then -Complex.I else Complex.I := by
      have h := congrFun (congrFun hT_sq true) true
      cases conj <;>
        simpa [e₀, optConj_false, optConj_true, matConj_apply, Matrix.mul_apply,
          Fintype.sum_bool, sq] using h
    have hβ_sq : β ^ 2 = e₀ ^ 2 := by
      rw [he0_sq]
      cases conj
      · simp only [s11, Bool.false_eq_true, ↓reduceIte] at hw_eq ⊢
        calc
          β ^ 2 = (-Complex.I) * (Complex.I * β ^ 2) := by ring_nf; simp
          _ = Complex.I := by rw [hw_eq]; ring
      · simp only [s11, ↓reduceIte] at hw_eq ⊢
        calc
          β ^ 2 = Complex.I * (-Complex.I * β ^ 2) := by ring_nf; simp
          _ = -Complex.I := by rw [hw_eq]; ring
    have hβ_or : β = e₀ ∨ β = -e₀ := sq_eq_sq_iff_eq_or_eq_neg.mp hβ_sq
    rcases hβ_or with rfl | rfl
    · left
      rw [hVT_diag]
      cases conj <;> ext a b <;> cases a <;> cases b <;>
        simp [e₀, optConj_false, optConj_true, matConj_apply, tGate_apply]
    · right
      rw [hVT_diag]
      cases conj <;> ext a b <;> cases a <;> cases b <;>
        simp [e₀, Cslib.Quantum.pauliZ_apply, optConj_false, optConj_true, matConj_apply,
          tGate_apply, Matrix.mul_apply]
  exact ⟨VT, hVT, (conjChannel_ofUnitary_iff U hU (model.channel .t) VT hVT).mp hΛT_VT, hVT_cases⟩

/-- **Theorem 5** (`th:universal`, `main.tex:534-555`): If a single-qubit quantum model
`(ρ̃, (Λ̃_x)_{x ∈ {s, s⁻¹, h, t}}, (M̃_+, M̃_-))` passes a single repetition of Protocol 1 with
probability `1` on `univGateSequences` (`eq:X_uni`) and `univGateOutcome` (`eq:outcomes_uni`)
under any probability distribution `μ` with `μ(x) > 0` for all `x ∈ univGateSequences`, then every
channel `Λ̃_x` is unitary and there exist a unitary `U ∈ U(2)` and a conjugation flag `conj : Bool`
such that `U_s = U S^{(*)} U†`, `U_{s⁻¹} = U (S†)^{(*)} U†`, `U_h = U H U†`,
`U_t ∈ {U T^{(*)} U†, U Z T^{(*)} U†}`, `ρ̃ = U |+⟩⟨+| U†`, and `M̃_+ = U |+⟩⟨+| U†`. -/
theorem selftest_universal_gate_set
    (model : QuantumModel UnivGateLabel Outcome Bool)
    (μ : List UnivGateLabel → ℝ)
    (hμ_pos : ∀ xs ∈ univGateSequences, 0 < μ xs)
    (hμ_sum : ∑ xs ∈ univGateSequences, μ xs = 1)
    (hpass : model.singleRoundPassProb univGateSequences univGateOutcome μ = 1) :
    ∃ (U_gate : UnivGateLabel → Matrix Bool Bool ℂ)
      (hU_gate : ∀ x, U_gate x ∈ Matrix.unitaryGroup Bool ℂ)
      (U : Matrix Bool Bool ℂ) (_ : U ∈ Matrix.unitaryGroup Bool ℂ)
      (conj : Bool),
      (∀ x : UnivGateLabel,
        model.channel x = QuantumChannel.ofUnitary (U_gate x) (hU_gate x)) ∧
      U_gate .s = U * optConj conj sGate * Uᴴ ∧
      U_gate .sInv = U * optConj conj sGateᴴ * Uᴴ ∧
      U_gate .h = U * hGate * Uᴴ ∧
      (U_gate .t = U * optConj conj tGate * Uᴴ ∨
        U_gate .t = U * (zGate * optConj conj tGate) * Uᴴ) ∧
      model.state = U * projPlus * Uᴴ ∧
      model.povm.effect .plus = U * projPlus * Uᴴ := by
  have hseq := model.outcomeProb_eq_one_of_singleRoundPassProb_eq_one
    univGateSequences univGateOutcome hμ_pos hμ_sum hpass
  -- Step 1: Apply Theorem 3 at `ε = 0` (`selftest_S_gate_ideal`) to the `{s, s⁻¹}` submodel.
  let mS : QuantumModel SGateLabel Outcome Bool :=
    { state := model.state
      state_isDensityMatrix := model.state_isDensityMatrix
      channel := fun x ↦ match x with
        | .s => model.channel .s
        | .sInv => model.channel .sInv
      povm := model.povm }
  have hmS_pass : sGateSingleRoundPassProb mS = 1 := by
    rw [sGateSingleRoundPassProb_eq]
    have h0 : mS.outcomeProb [] .plus = 1 := by
      rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_nil]
      simpa [mS, univGateOutcome_nil, QuantumModel.outcomeProb_eq,
        QuantumModel.applySequence_nil] using hseq [] (by decide)
    have h1 : mS.outcomeProb [.s, .sInv] .plus = 1 := by
      rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_pair]
      simpa [mS, univGateOutcome_s_sInv, QuantumModel.outcomeProb_eq,
        QuantumModel.applySequence_pair] using hseq [.s, .sInv] (by decide)
    have h2 : mS.outcomeProb [.sInv, .s] .plus = 1 := by
      rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_pair]
      simpa [mS, univGateOutcome_sInv_s, QuantumModel.outcomeProb_eq,
        QuantumModel.applySequence_pair] using hseq [.sInv, .s] (by decide)
    have h3 : mS.outcomeProb [.s, .s] .minus = 1 := by
      rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_pair]
      simpa [mS, univGateOutcome_s_s, QuantumModel.outcomeProb_eq,
        QuantumModel.applySequence_pair] using hseq [.s, .s] (by decide)
    have h4 : mS.outcomeProb [.sInv, .sInv] .minus = 1 := by
      rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_pair]
      simpa [mS, univGateOutcome_sInv_sInv, QuantumModel.outcomeProb_eq,
        QuantumModel.applySequence_pair] using hseq [.sInv, .sInv] (by decide)
    rw [h0, h1, h2, h3, h4]
    norm_num
  obtain ⟨U₀, hU₀, hUs_eq, hUsi_eq, hρ₀, hMp₀, hMm₀⟩ := selftest_S_gate_ideal mS hmS_pass
  -- Steps 2–3: Self-test `H` and resolve `(U, conj)`.
  obtain ⟨U, hU, conj, hch_s, hch_si, hch_h, hρ, hMp, hMm⟩ :=
    selftest_hadamard_gauge model U₀ hU₀ hUs_eq hUsi_eq hρ₀ hMp₀ hMm₀
      (hseq [.s, .h, .s] (by decide)) (hseq [.sInv, .h, .s] (by decide))
      (hseq [.h, .h] (by decide)) (hseq [.h, .s, .h] (by decide))
  -- Step 4: Self-test `T ∈ {T^{(*)}, Z T^{(*)}}`.
  obtain ⟨VT, hVT, hch_t, hVT_cases⟩ :=
    selftest_tGate_from_gauge model U hU conj hch_s hch_h hρ hMp hMm
      (hseq [.h, .t, .h] (by decide)) (hseq [.s, .s, .h, .t, .h] (by decide))
      (hseq [.t, .t, .s] (by decide))
  let U_gate : UnivGateLabel → Matrix Bool Bool ℂ
    | .s => U * optConj conj sGate * Uᴴ
    | .sInv => U * optConj conj sGateᴴ * Uᴴ
    | .h => U * hGate * Uᴴ
    | .t => U * VT * Uᴴ
  have hU_gate : ∀ x : UnivGateLabel, U_gate x ∈ Matrix.unitaryGroup Bool ℂ := by
    intro x
    cases x
    · exact unitaryGroup_conj_optConj hU sGate_mem_unitaryGroup conj
    · exact unitaryGroup_conj_optConj hU (unitaryGroup_conjTranspose sGate_mem_unitaryGroup) conj
    · exact unitaryGroup_conj hU Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
    · exact unitaryGroup_conj hU hVT
  refine ⟨U_gate, hU_gate, U, hU, conj, ?_, rfl, rfl, rfl, ?_, hρ, hMp⟩
  · intro x
    cases x
    · exact hch_s
    · exact hch_si
    · exact hch_h
    · exact hch_t
  · rcases hVT_cases with h | h
    · left; simp [U_gate, h]
    · right; simp [U_gate, h]

/-- Alternative target universal single-qubit quantum model
`(|+⟩⟨+|, (S, S†, H, ZT), (|+⟩⟨+|, |-⟩⟨-|))` (`main.tex:534-555`), corresponding to the second
square root `Z T` of `S`. -/
noncomputable def univTargetModelZT : UnitaryTargetModel UnivGateLabel Outcome Bool where
  state := projPlus
  state_isDensityMatrix := isDensityMatrix_projPlus
  gate x := match x with
    | .s => sGate
    | .sInv => sGateᴴ
    | .h => hGate
    | .t => zGate * tGate
  gate_mem_unitaryGroup x := by
    cases x
    · exact sGate_mem_unitaryGroup
    · exact unitaryGroup_conjTranspose sGate_mem_unitaryGroup
    · exact Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
    · exact unitaryGroup_mul Cslib.Quantum.pauliZ_mem_unitaryGroup tGate_mem_unitaryGroup
  povm := pmPOVM

@[simp]
theorem univTargetModelZT_state : univTargetModelZT.state = projPlus := by rfl

@[simp]
theorem univTargetModelZT_gate_s : univTargetModelZT.gate .s = sGate := by rfl

@[simp]
theorem univTargetModelZT_gate_sInv : univTargetModelZT.gate .sInv = sGateᴴ := by rfl

@[simp]
theorem univTargetModelZT_gate_h : univTargetModelZT.gate .h = hGate := by rfl

@[simp]
theorem univTargetModelZT_gate_t : univTargetModelZT.gate .t = zGate * tGate := by rfl

@[simp]
theorem univTargetModelZT_povm : univTargetModelZT.povm = pmPOVM := by rfl

private theorem optConj_projPlus (c : Bool) : optConj c projPlus = projPlus := by
  cases c
  · exact optConj_false projPlus
  · ext a b
    simp [optConj_true, matConj_apply, projPlus_apply]

private theorem optConj_projMinus (c : Bool) : optConj c projMinus = projMinus := by
  cases c
  · exact optConj_false projMinus
  · ext a b
    cases a <;> cases b <;> simp [optConj_true, matConj_apply, projMinus_apply]

private theorem optConj_hGate (c : Bool) : optConj c hGate = hGate := by
  cases c
  · exact optConj_false hGate
  · ext a b
    cases a <;> cases b <;>
      simp [optConj_true, matConj_apply, Cslib.Quantum.Gate.hadamardMatrix]

private theorem optConj_zGate (c : Bool) : optConj c zGate = zGate := by
  cases c
  · exact optConj_false zGate
  · ext a b
    cases a <;> cases b <;> simp [optConj_true, matConj_apply, Cslib.Quantum.pauliZ_apply]

/-- **Theorem 5 in Definition 2 (`ImplementsCorrectly`) form** (`main.tex:337-346, 534-555`):
any single-qubit quantum model passing Protocol 1 on `univGateSequences` with probability `1`
under a strictly positive sampling distribution `μ` implements either `univTargetModel` (with `T`)
or `univTargetModelZT` (with `Z T`) correctly up to unitary gauge and optional entrywise complex
conjugation. -/
theorem selftest_universal_gate_set_implementsCorrectly
    (model : QuantumModel UnivGateLabel Outcome Bool)
    (μ : List UnivGateLabel → ℝ)
    (hμ_pos : ∀ xs ∈ univGateSequences, 0 < μ xs)
    (hμ_sum : ∑ xs ∈ univGateSequences, μ xs = 1)
    (hpass : model.singleRoundPassProb univGateSequences univGateOutcome μ = 1) :
    ImplementsCorrectly univTargetModel model ∨ ImplementsCorrectly univTargetModelZT model := by
  obtain ⟨U_gate, hU_gate, U, hU, conj, hch, hs, hsi, hh, ht, hρ, hMp⟩ :=
    selftest_universal_gate_set model μ hμ_pos hμ_sum hpass
  have hU1 : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hMm : model.povm.effect .minus = U * projMinus * Uᴴ := by
    have hsum : model.povm.effect .plus + model.povm.effect .minus = 1 := by
      have h := model.povm.sum_effect
      change ∑ a ∈ ({.plus, .minus} : Finset Outcome), model.povm.effect a = 1 at h
      rwa [Finset.sum_pair (by decide)] at h
    have hpm : U * projPlus * Uᴴ + U * projMinus * Uᴴ = 1 := by
      rw [← Matrix.add_mul, ← Matrix.mul_add, projPlus_add_projMinus, Matrix.mul_one, hU1]
    rw [hMp] at hsum
    exact add_left_cancel (hsum.trans hpm.symm)
  have hρ' : model.state = U * optConj conj projPlus * Uᴴ := by rw [optConj_projPlus, hρ]
  have hM' : ∀ a : Outcome, model.povm.effect a = U * optConj conj (pmPOVM.effect a) * Uᴴ := by
    intro a
    cases a
    · simp only [pmPOVM_effect_plus, optConj_projPlus, hMp]
    · simp only [pmPOVM_effect_minus, optConj_projMinus, hMm]
  have hch_s : model.channel .s = QuantumChannel.ofUnitary (U * optConj conj sGate * Uᴴ)
      (unitaryGroup_conj_optConj hU sGate_mem_unitaryGroup conj) :=
    (hch .s).trans (QuantumChannel.ofUnitary_congr hs)
  have hch_si : model.channel .sInv = QuantumChannel.ofUnitary (U * optConj conj sGateᴴ * Uᴴ)
      (unitaryGroup_conj_optConj hU (unitaryGroup_conjTranspose sGate_mem_unitaryGroup) conj) :=
    (hch .sInv).trans (QuantumChannel.ofUnitary_congr hsi)
  have hch_h : model.channel .h = QuantumChannel.ofUnitary (U * optConj conj hGate * Uᴴ)
      (unitaryGroup_conj_optConj hU Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup conj) :=
    (hch .h).trans (QuantumChannel.ofUnitary_congr (by rw [hh, optConj_hGate]))
  rcases ht with ht | ht
  · left
    rw [implementsCorrectly_iff]
    refine ⟨U, hU, conj, ?_, ?_, ?_⟩
    · simpa only [univTargetModel_state] using hρ'
    · intro x
      cases x
      · exact hch_s.trans (QuantumChannel.ofUnitary_congr (by simp [univTargetModel_gate_s]))
      · exact hch_si.trans (QuantumChannel.ofUnitary_congr (by simp [univTargetModel_gate_sInv]))
      · exact hch_h.trans (QuantumChannel.ofUnitary_congr (by simp [univTargetModel_gate_h]))
      · exact (hch .t).trans (QuantumChannel.ofUnitary_congr (by simp [ht, univTargetModel_gate_t]))
    · intro a
      simpa only [univTargetModel_povm] using hM' a
  · right
    rw [implementsCorrectly_iff]
    refine ⟨U, hU, conj, ?_, ?_, ?_⟩
    · simpa only [univTargetModelZT_state] using hρ'
    · intro x
      cases x
      · exact hch_s.trans (QuantumChannel.ofUnitary_congr (by simp [univTargetModelZT_gate_s]))
      · exact hch_si.trans (QuantumChannel.ofUnitary_congr (by simp [univTargetModelZT_gate_sInv]))
      · exact hch_h.trans (QuantumChannel.ofUnitary_congr (by simp [univTargetModelZT_gate_h]))
      · refine (hch .t).trans (QuantumChannel.ofUnitary_congr ?_)
        rw [ht, univTargetModelZT_gate_t]
        cases conj
        · simp only [optConj_false]
        · rw [optConj_true, optConj_true, matConj_mul, ← optConj_true zGate, optConj_zGate]
    · intro a
      simpa only [univTargetModelZT_povm] using hM' a

/-- **Statistical invariance under Definition 2** (`main.tex:337-346`): if `impl` implements a
unitary target model `target` correctly up to unitary gauge `U` and optional entrywise complex
conjugation, then `impl` reproduces the exact outcome probabilities of `target` on every gate
sequence `xs` and outcome `a`. -/
theorem ImplementsCorrectly.outcomeProb_eq
    {X A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    {target : UnitaryTargetModel X A ι} {impl : QuantumModel X A ι}
    (himpl : ImplementsCorrectly target impl) (xs : List X) (a : A) :
    impl.outcomeProb xs a = target.toQuantumModel.outcomeProb xs a := by
  obtain ⟨U, hU, conj, hρ, hch, hM⟩ := (implementsCorrectly_iff target impl).mp himpl
  have hU2 : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hopt_mul (A B : Matrix ι ι ℂ) : optConj conj (A * B) = optConj conj A * optConj conj B := by
    cases conj
    · simp only [optConj_false]
    · simp only [optConj_true]; exact matConj_mul A B
  have hseq : impl.applySequence xs =
      U * optConj conj (target.toQuantumModel.applySequence xs) * Uᴴ := by
    induction xs using List.reverseRecOn with
    | nil =>
      simpa only [QuantumModel.applySequence_nil, UnitaryTargetModel.toQuantumModel_state] using hρ
    | append_singleton xs x ih =>
      rw [QuantumModel.applySequence_snoc, QuantumModel.applySequence_snoc, ih, hch x,
        UnitaryTargetModel.toQuantumModel_channel, QuantumChannel.ofUnitary_apply,
        QuantumChannel.ofUnitary_apply]
      have h1 :
          (U * optConj conj (target.gate x) * Uᴴ) *
              (U * optConj conj (target.toQuantumModel.applySequence xs) * Uᴴ) *
              (U * optConj conj (target.gate x) * Uᴴ)ᴴ =
            U * optConj conj (target.gate x) * (Uᴴ * U) *
              optConj conj (target.toQuantumModel.applySequence xs) * (Uᴴ * U) *
              (optConj conj (target.gate x))ᴴ * Uᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [h1, hU2]
      simp only [Matrix.mul_one, hopt_mul, optConj_conjTranspose, Matrix.mul_assoc]
  rw [QuantumModel.outcomeProb_eq, QuantumModel.outcomeProb_eq, hseq, hM a,
    UnitaryTargetModel.toQuantumModel_povm]
  have hmul :
      (U * optConj conj (target.povm.effect a) * Uᴴ) *
          (U * optConj conj (target.toQuantumModel.applySequence xs) * Uᴴ) =
        U * optConj conj (target.povm.effect a * target.toQuantumModel.applySequence xs) * Uᴴ := by
    calc
      (U * optConj conj (target.povm.effect a) * Uᴴ) *
          (U * optConj conj (target.toQuantumModel.applySequence xs) * Uᴴ)
          = U * optConj conj (target.povm.effect a) * (Uᴴ * U) *
              optConj conj (target.toQuantumModel.applySequence xs) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (optConj conj (target.povm.effect a) *
            optConj conj (target.toQuantumModel.applySequence xs)) * Uᴴ := by
            rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * optConj conj (target.povm.effect a * target.toQuantumModel.applySequence xs) * Uᴴ :=
            by rw [hopt_mul]
  rw [hmul, Matrix.trace_mul_cycle, hU2, Matrix.one_mul]
  cases conj
  · simp only [optConj_false]
  · simp only [optConj_true, Matrix.trace, Matrix.diag_apply, matConj_apply, Complex.re_sum,
      Complex.star_def, Complex.conj_re]

/-- Any model implementing `target` correctly achieves the exact same single-round passing
probability as `target` on every protocol `(S, f, μ)`. -/
theorem ImplementsCorrectly.singleRoundPassProb_eq
    {X A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    {target : UnitaryTargetModel X A ι} {impl : QuantumModel X A ι}
    (himpl : ImplementsCorrectly target impl)
    (S : Finset (List X)) (f : List X → A) (μ : List X → ℝ) :
    impl.singleRoundPassProb S f μ = target.toQuantumModel.singleRoundPassProb S f μ := by
  simp only [QuantumModel.singleRoundPassProb_eq]
  exact Finset.sum_congr rfl fun xs _ ↦ by rw [himpl.outcomeProb_eq xs (f xs)]

/-- Shared completeness core for any universal target model whose `.t` gate `V` fixes `|0⟩⟨0|` and
`|1⟩⟨1|` and satisfies `V² = S`. -/
private theorem univTargetModel_passProb_eq_one_of_sqrtS
    (target : UnitaryTargetModel UnivGateLabel Outcome Bool)
    (hρ : target.state = projPlus) (hM : target.povm = pmPOVM)
    (hs : target.gate .s = sGate) (hsi : target.gate .sInv = sGateᴴ)
    (hh : target.gate .h = hGate)
    (hV0 : target.gate .t * Cslib.Quantum.pureState ket0 * (target.gate .t)ᴴ =
      Cslib.Quantum.pureState ket0)
    (hV1 : target.gate .t * Cslib.Quantum.pureState ket1 * (target.gate .t)ᴴ =
      Cslib.Quantum.pureState ket1)
    (hV2 : target.gate .t * target.gate .t = sGate)
    (μ : List UnivGateLabel → ℝ) (hμ_sum : ∑ xs ∈ univGateSequences, μ xs = 1) :
    target.toQuantumModel.singleRoundPassProb univGateSequences univGateOutcome μ = 1 := by
  let m := target.toQuantumModel
  have hS_Si : sGate * sGateᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp sGate_mem_unitaryGroup
  have hSi_S : sGateᴴ * sGate = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp sGate_mem_unitaryGroup
  have hSi_sq : sGateᴴ * sGateᴴ = zGate := by
    rw [← Matrix.conjTranspose_mul, sGate_mul_sGate, Cslib.Quantum.pauliZ_isHermitian.eq]
  have hH_herm : hGateᴴ = hGate := Cslib.Quantum.Gate.star_hadamardMatrix
  have hH_sq : hGate * hGate = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
    rw [Matrix.star_eq_conjTranspose] at h
    simpa [hH_herm] using h
  have hH_ketpI : hGate * Cslib.Quantum.pureState ketPlusI * hGateᴴ =
      Cslib.Quantum.pureState ketMinusI := by
    ext a b
    cases a <;> cases b <;>
      simp [Cslib.Quantum.Gate.hadamardMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Cslib.Quantum.pureState_apply, ketPlusI, ketMinusI] <;>
      ring_nf <;>
      simp [sqrt2_c_sq, sqrt2_c_pow4, Complex.I_sq] <;>
      ring
  have hH_ketmI : hGate * Cslib.Quantum.pureState ketMinusI * hGateᴴ =
      Cslib.Quantum.pureState ketPlusI := by
    have h := congrArg (fun M ↦ hGate * M * hGateᴴ) hH_ketpI
    rw [hH_herm] at h ⊢
    have hlhs : hGate * (hGate * Cslib.Quantum.pureState ketPlusI * hGate) * hGate =
        Cslib.Quantum.pureState ketPlusI := by
      calc
        hGate * (hGate * Cslib.Quantum.pureState ketPlusI * hGate) * hGate
            = (hGate * hGate) * Cslib.Quantum.pureState ketPlusI * (hGate * hGate) := by
              simp only [Matrix.mul_assoc]
        _ = Cslib.Quantum.pureState ketPlusI := by rw [hH_sq, Matrix.one_mul, Matrix.mul_one]
    rw [hlhs] at h
    exact h.symm
  have hS_ket0 : sGate * Cslib.Quantum.pureState ket0 * sGateᴴ = Cslib.Quantum.pureState ket0 := by
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Cslib.Quantum.pureState_apply, ket0]
  have htr_pp : (projPlus * projPlus).trace.re = 1 := by
    rw [projPlus_eq_pureState, Cslib.Quantum.pureState_mul_self_of_norm_eq_one _ norm_ketPlus,
      ← projPlus_eq_pureState, isDensityMatrix_projPlus.trace_eq_one, Complex.one_re]
  have htr_mm : (projMinus * projMinus).trace.re = 1 := by
    rw [projMinus_eq_pureState, Cslib.Quantum.pureState_mul_self_of_norm_eq_one _ norm_ketMinus,
      ← projMinus_eq_pureState, isDensityMatrix_projMinus.trace_eq_one, Complex.one_re]
  have hconj_comp (A B σ : Matrix Bool Bool ℂ) :
      A * (B * σ * Bᴴ) * Aᴴ = (A * B) * σ * (A * B)ᴴ := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hall1 : ∀ xs ∈ univGateSequences, m.outcomeProb xs (univGateOutcome xs) = 1 := by
    intro xs hxs
    rw [mem_univGateSequences_iff] at hxs
    rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_nil]
      simpa [m, univGateOutcome_nil, hρ, hM] using htr_pp
    · rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_pair]
      simp only [m, univGateOutcome_s_sInv, UnitaryTargetModel.toQuantumModel_povm,
        UnitaryTargetModel.toQuantumModel_channel, UnitaryTargetModel.toQuantumModel_state,
        hM, hs, hsi, hρ, pmPOVM_effect_plus, QuantumChannel.ofUnitary_apply]
      rw [hconj_comp, hSi_S, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]; exact htr_pp
    · rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_pair]
      simp only [m, univGateOutcome_sInv_s, UnitaryTargetModel.toQuantumModel_povm,
        UnitaryTargetModel.toQuantumModel_channel, UnitaryTargetModel.toQuantumModel_state,
        hM, hs, hsi, hρ, pmPOVM_effect_plus, QuantumChannel.ofUnitary_apply]
      rw [hconj_comp, hS_Si, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]; exact htr_pp
    · rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_pair]
      simp only [m, univGateOutcome_s_s, UnitaryTargetModel.toQuantumModel_povm,
        UnitaryTargetModel.toQuantumModel_channel, UnitaryTargetModel.toQuantumModel_state,
        hM, hs, hρ, pmPOVM_effect_minus, QuantumChannel.ofUnitary_apply]
      rw [hconj_comp, sGate_mul_sGate, zGate_conj_projPlus]; exact htr_mm
    · rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_pair]
      simp only [m, univGateOutcome_sInv_sInv, UnitaryTargetModel.toQuantumModel_povm,
        UnitaryTargetModel.toQuantumModel_channel, UnitaryTargetModel.toQuantumModel_state,
        hM, hsi, hρ, pmPOVM_effect_minus, QuantumChannel.ofUnitary_apply]
      rw [hconj_comp, hSi_sq, zGate_conj_projPlus]; exact htr_mm
    · rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_triple]
      simp only [m, univGateOutcome_s_h_s, UnitaryTargetModel.toQuantumModel_povm,
        UnitaryTargetModel.toQuantumModel_channel, UnitaryTargetModel.toQuantumModel_state,
        hM, hs, hh, hρ, pmPOVM_effect_plus, QuantumChannel.ofUnitary_apply]
      rw [sGate_conj_projPlus, hH_ketpI, ← sGateDag_conj_projPlus]
      have hstep : sGate * (sGateᴴ * projPlus * sGate) * sGateᴴ =
          (sGate * sGateᴴ) * projPlus * (sGate * sGateᴴ) := by simp only [Matrix.mul_assoc]
      rw [hstep, hS_Si, Matrix.one_mul, Matrix.mul_one]
      exact htr_pp
    · rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_triple]
      simp only [m, univGateOutcome_sInv_h_s, UnitaryTargetModel.toQuantumModel_povm,
        UnitaryTargetModel.toQuantumModel_channel, UnitaryTargetModel.toQuantumModel_state,
        hM, hs, hsi, hh, hρ, pmPOVM_effect_minus, QuantumChannel.ofUnitary_apply]
      rw [Matrix.conjTranspose_conjTranspose, sGateDag_conj_projPlus, hH_ketmI,
        ← sGateDag_conj_projMinus]
      have hstep : sGate * (sGateᴴ * projMinus * sGate) * sGateᴴ =
          (sGate * sGateᴴ) * projMinus * (sGate * sGateᴴ) := by simp only [Matrix.mul_assoc]
      rw [hstep, hS_Si, Matrix.one_mul, Matrix.mul_one]
      exact htr_mm
    · rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_pair]
      simp only [m, univGateOutcome_h_h, UnitaryTargetModel.toQuantumModel_povm,
        UnitaryTargetModel.toQuantumModel_channel, UnitaryTargetModel.toQuantumModel_state,
        hM, hh, hρ, pmPOVM_effect_plus, QuantumChannel.ofUnitary_apply]
      rw [hconj_comp, hH_sq, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]; exact htr_pp
    · rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_triple]
      simp only [m, univGateOutcome_h_s_h, UnitaryTargetModel.toQuantumModel_povm,
        UnitaryTargetModel.toQuantumModel_channel, UnitaryTargetModel.toQuantumModel_state,
        hM, hs, hh, hρ, pmPOVM_effect_plus, QuantumChannel.ofUnitary_apply]
      rw [hGate_conj_projPlus, hS_ket0, hGate_conj_ket0]; exact htr_pp
    · rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_triple]
      simp only [m, univGateOutcome_h_t_h, UnitaryTargetModel.toQuantumModel_povm,
        UnitaryTargetModel.toQuantumModel_channel, UnitaryTargetModel.toQuantumModel_state,
        hM, hh, hρ, pmPOVM_effect_plus, QuantumChannel.ofUnitary_apply]
      rw [hGate_conj_projPlus, hV0, hGate_conj_ket0]; exact htr_pp
    · rw [QuantumModel.outcomeProb_eq, applySequence_five]
      simp only [m, univGateOutcome_s_s_h_t_h, UnitaryTargetModel.toQuantumModel_povm,
        UnitaryTargetModel.toQuantumModel_channel, UnitaryTargetModel.toQuantumModel_state,
        hM, hs, hh, hρ, pmPOVM_effect_minus, QuantumChannel.ofUnitary_apply]
      rw [hconj_comp sGate sGate projPlus, sGate_mul_sGate, zGate_conj_projPlus,
        hGate_conj_projMinus, hV1, hGate_conj_ket1]
      exact htr_mm
    · rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_triple]
      simp only [m, univGateOutcome_t_t_s, UnitaryTargetModel.toQuantumModel_povm,
        UnitaryTargetModel.toQuantumModel_channel, UnitaryTargetModel.toQuantumModel_state,
        hM, hs, hρ, pmPOVM_effect_minus, QuantumChannel.ofUnitary_apply]
      rw [hconj_comp (target.gate .t) (target.gate .t) projPlus, hV2,
        hconj_comp sGate sGate projPlus, sGate_mul_sGate, zGate_conj_projPlus]
      exact htr_mm
  rw [QuantumModel.singleRoundPassProb_eq]
  calc
    ∑ xs ∈ univGateSequences, μ xs * m.outcomeProb xs (univGateOutcome xs)
        = ∑ xs ∈ univGateSequences, μ xs * 1 :=
          Finset.sum_congr rfl fun xs hxs ↦ by rw [hall1 xs hxs]
    _ = 1 := by simpa only [mul_one] using hμ_sum

/-- **Completeness of Protocol 1 for the universal gate set (`T` target)** (`main.tex:514-531`):
the target model `(|+⟩⟨+|, (S, S†, H, T), (|+⟩⟨+|, |-⟩⟨-|))` passes Protocol 1 on
`univGateSequences` with probability `1` under any probability distribution `μ`. -/
theorem univTargetModel_passProb_eq_one (μ : List UnivGateLabel → ℝ)
    (hμ_sum : ∑ xs ∈ univGateSequences, μ xs = 1) :
    univTargetModel.toQuantumModel.singleRoundPassProb univGateSequences univGateOutcome μ = 1 := by
  have hexp :
      Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))) = 1 := by
    have h :=
      congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp tGate_mem_unitaryGroup) true) true
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  refine univTargetModel_passProb_eq_one_of_sqrtS univTargetModel univTargetModel_state
    univTargetModel_povm univTargetModel_gate_s univTargetModel_gate_sInv univTargetModel_gate_h
    ?_ ?_ (by rw [univTargetModel_gate_t]; exact tGate_mul_tGate) μ hμ_sum
  · ext a b
    cases a <;> cases b <;>
      simp [univTargetModel_gate_t, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Cslib.Quantum.pureState_apply, ket0]
  · ext a b
    cases a <;> cases b <;>
      simp [univTargetModel_gate_t, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Cslib.Quantum.pureState_apply, ket1, hexp]

/-- **Completeness of Protocol 1 for the universal gate set (`Z T` target)** (`main.tex:534-555`):
the alternative target model `(|+⟩⟨+|, (S, S†, H, ZT), (|+⟩⟨+|, |-⟩⟨-|))` also passes Protocol 1
on `univGateSequences` with probability `1` under any probability distribution `μ`. -/
theorem univTargetModelZT_passProb_eq_one (μ : List UnivGateLabel → ℝ)
    (hμ_sum : ∑ xs ∈ univGateSequences, μ xs = 1) :
    univTargetModelZT.toQuantumModel.singleRoundPassProb univGateSequences univGateOutcome μ =
      1 := by
  have hexp :
      Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))) = 1 := by
    have h :=
      congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp tGate_mem_unitaryGroup) true) true
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hZT_sq : (zGate * tGate) * (zGate * tGate) = sGate := by
    have hcomm : tGate * zGate = zGate * tGate := by
      ext a b
      cases a <;> cases b <;>
        simp [Cslib.Quantum.pauliZ_apply, Matrix.mul_apply, tGate_apply]
    calc
      (zGate * tGate) * (zGate * tGate) = zGate * (tGate * zGate) * tGate := by
        simp only [Matrix.mul_assoc]
      _ = (zGate * zGate) * (tGate * tGate) := by rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = sGate := by rw [Cslib.Quantum.pauliZ_mul_self, Matrix.one_mul, tGate_mul_tGate]
  refine univTargetModel_passProb_eq_one_of_sqrtS univTargetModelZT rfl rfl rfl rfl rfl ?_ ?_
    hZT_sq μ hμ_sum
  · ext a b
    cases a <;> cases b <;>
      simp [univTargetModelZT_gate_t, Cslib.Quantum.pauliZ_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Cslib.Quantum.pureState_apply, ket0]
  · ext a b
    cases a <;> cases b <;>
      simp [univTargetModelZT_gate_t, Cslib.Quantum.pauliZ_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Cslib.Quantum.pureState_apply, ket1, hexp]

end UniversalMain

end Papers.arxiv_2401_17006
