module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lila Cadi Tazi, David Muñoz Ramo, Alex J.
   W. Thom, "Shallow Quantum Scalar Products with Phase Information", arXiv:2411.19072 (v1),
   https://arxiv.org/abs/2411.19072v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Papers.arxiv_2411_19072.SingleQubitGates

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Single-Qubit $T$ / $T^\dagger$ Gates and Multi-Qubit Single-Site Unitary Lifts

This module defines the $T$ and $T^\dagger$ phase gates on `QubitSpace 1` together with the
unitary lift `applyAt i U` applying any single-qubit unitary `U : QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1`
to qubit `i : Fin n` of `QubitSpace n`.

## Main declarations

- `Papers.arxiv_2411_19072.tPhase`, `Papers.arxiv_2411_19072.tGateMat`,
  `Papers.arxiv_2411_19072.tDagGateMat`, `Papers.arxiv_2411_19072.tGate`,
  `Papers.arxiv_2411_19072.tDagGate`: eighth-root-of-unity phase $e^{i\pi/4}$, $T$ and
  $T^\dagger$ matrices in $\mathrm{U}(2)$, and unitary operators on `QubitSpace 1`.
- `Papers.arxiv_2411_19072.applyAt`, `Papers.arxiv_2411_19072.applyAt_ket`,
  `Papers.arxiv_2411_19072.applyAt_hadamard_ket`, `Papers.arxiv_2411_19072.applyAt_tGate_ket`,
  `Papers.arxiv_2411_19072.applyAt_tDagGate_ket`,
  `Papers.arxiv_2411_19072.applyAt_xGate_ket`: lifting a single-qubit unitary onto qubit
  `i : Fin n` and evaluating on computational basis states.
- `Papers.arxiv_2411_19072.linearIsometryEquiv_eq_of_ket`: computational-basis extensionality
  for unitary operators on `QubitSpace n`.

## Source correspondence

- `main.tex` (`arXiv:2411.19072v1`):
  - Single-qubit $H, T, T^\dagger, X$ primitives underlying CSWAP and zero-control gate
    decompositions (`main.tex:137, 331-332, 406`): `tGate`, `tDagGate`, `applyAt`

## Formalization Notes

None in this gate-lifting module.
-/

public section

namespace Papers.arxiv_2411_19072

open QuantumInformation
open scoped BigOperators InnerProductSpace ComplexOrder

section PhaseAndSingleQubitLift

/-- Eighth root of unity $e^{i\pi/4}$ appearing in the $T$ gate. -/
noncomputable def tPhase : ℂ :=
  Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)

/-- Definitional expansion of `tPhase`. -/
lemma tPhase_def : tPhase = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
  unfold tPhase; rfl

/-- `tPhase` has unit modulus: $e^{i\pi/4} e^{-i\pi/4} = 1$. -/
lemma tPhase_mul_conj : tPhase * starRingEnd ℂ tPhase = 1 := by
  unfold tPhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h0 : ((Real.pi / 4 : ℝ) : ℂ) * Complex.I +
      starRingEnd ℂ (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = 0 := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [h0, Complex.exp_zero]

/-- Product of `starRingEnd ℂ tPhase` and `tPhase` is `1`. -/
lemma conj_tPhase_mul_tPhase : starRingEnd ℂ tPhase * tPhase = 1 := by
  rw [mul_comm, tPhase_mul_conj]

/-- Squaring `tPhase` yields $i$: $(e^{i\pi/4})^2 = i$. -/
lemma tPhase_sq : tPhase ^ 2 = Complex.I := by
  unfold tPhase
  rw [sq, ← Complex.exp_add]
  have hpi2 : ((Real.pi / 4 : ℝ) : ℂ) * Complex.I + ((Real.pi / 4 : ℝ) : ℂ) * Complex.I =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hpi2, Complex.exp_mul_I]
  simp

/-- Squaring `starRingEnd ℂ tPhase` yields $-i$. -/
lemma conj_tPhase_sq : (starRingEnd ℂ tPhase) ^ 2 = -Complex.I := by
  rw [← map_pow, tPhase_sq, Complex.conj_I]

/-- Matrix representation of the single-qubit $T = \mathrm{diag}(1, e^{i\pi/4})$ gate. -/
noncomputable def tGateMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, tPhase]

/-- Matrix representation of the adjoint $T^\dagger = \mathrm{diag}(1, e^{-i\pi/4})$ gate. -/
noncomputable def tDagGateMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, starRingEnd ℂ tPhase]

/-- `tGateMat` belongs to $\mathrm{U}(2)$. -/
lemma tGateMat_mem_unitaryGroup : tGateMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tGateMat, Matrix.mul_apply, Fin.sum_univ_two, tPhase_mul_conj]

/-- `tDagGateMat` belongs to $\mathrm{U}(2)$. -/
lemma tDagGateMat_mem_unitaryGroup : tDagGateMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tDagGateMat, Matrix.mul_apply, Fin.sum_univ_two, conj_tPhase_mul_tPhase]

private noncomputable def finTwoUnitaryGate (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1 :=
  (singleQubitSpaceEquiv.trans (Matrix.UnitaryGroup.toLinearIsometryEquiv U)).trans
    singleQubitSpaceEquiv.symm

private lemma singleQubitIndexEquiv_symm_zero' :
    singleQubitIndexEquiv.symm 0 = ![false] := by
  ext i; fin_cases i; simp [finTwoEquiv]

private lemma singleQubitIndexEquiv_symm_one' :
    singleQubitIndexEquiv.symm 1 = ![true] := by
  ext i; fin_cases i; simp [finTwoEquiv]

private lemma finTwoUnitaryGate_ket0 (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    finTwoUnitaryGate U ket0 = (U.1 0 0) • ket0 + (U.1 1 0) • ket1 := by
  ext x
  have hx : x = ![false] ∨ x = ![true] := by
    cases h0 : x 0
    · left; ext i; fin_cases i; exact h0
    · right; ext i; fin_cases i; exact h0
  simp only [finTwoUnitaryGate, LinearIsometryEquiv.trans_apply,
    singleQubitSpaceEquiv_symm_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket0_def, ket1_def, ket_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, singleQubitSpaceEquiv_apply,
    singleQubitIndexEquiv_symm_zero', singleQubitIndexEquiv_symm_one',
    singleQubitIndexEquiv_apply, finTwoEquiv]
  rcases hx with rfl | rfl <;> simp

private lemma finTwoUnitaryGate_ket1 (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    finTwoUnitaryGate U ket1 = (U.1 0 1) • ket0 + (U.1 1 1) • ket1 := by
  ext x
  have hx : x = ![false] ∨ x = ![true] := by
    cases h0 : x 0
    · left; ext i; fin_cases i; exact h0
    · right; ext i; fin_cases i; exact h0
  simp only [finTwoUnitaryGate, LinearIsometryEquiv.trans_apply,
    singleQubitSpaceEquiv_symm_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket0_def, ket1_def, ket_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, singleQubitSpaceEquiv_apply,
    singleQubitIndexEquiv_symm_zero', singleQubitIndexEquiv_symm_one',
    singleQubitIndexEquiv_apply, finTwoEquiv]
  rcases hx with rfl | rfl <;> simp

/-- Single-qubit $T$ gate on `QubitSpace 1`. -/
noncomputable def tGate : QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1 :=
  finTwoUnitaryGate ⟨tGateMat, tGateMat_mem_unitaryGroup⟩

/-- Single-qubit $T^\dagger$ gate on `QubitSpace 1`. -/
noncomputable def tDagGate : QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1 :=
  finTwoUnitaryGate ⟨tDagGateMat, tDagGateMat_mem_unitaryGroup⟩

/-- Action of `tGate` on $|0\rangle$. -/
@[simp] lemma tGate_ket0 : tGate ket0 = ket0 := by
  unfold tGate; rw [finTwoUnitaryGate_ket0]; simp [tGateMat]

/-- Action of `tGate` on $|1\rangle$. -/
@[simp] lemma tGate_ket1 : tGate ket1 = tPhase • ket1 := by
  unfold tGate; rw [finTwoUnitaryGate_ket1]; simp [tGateMat]

/-- Action of `tDagGate` on $|0\rangle$. -/
@[simp] lemma tDagGate_ket0 : tDagGate ket0 = ket0 := by
  unfold tDagGate; rw [finTwoUnitaryGate_ket0]; simp [tDagGateMat]

/-- Action of `tDagGate` on $|1\rangle$. -/
@[simp] lemma tDagGate_ket1 : tDagGate ket1 = (starRingEnd ℂ tPhase) • ket1 := by
  unfold tDagGate; rw [finTwoUnitaryGate_ket1]; simp [tDagGateMat]

/-- `tDagGate` is the inverse of `tGate`. -/
@[simp] lemma tGate_symm : tGate.symm = tDagGate := by
  have hinv : (⟨tGateMat, tGateMat_mem_unitaryGroup⟩ : Matrix.unitaryGroup (Fin 2) ℂ)⁻¹ =
      ⟨tDagGateMat, tDagGateMat_mem_unitaryGroup⟩ := by
    ext i j
    rw [Matrix.UnitaryGroup.inv_apply, Matrix.star_apply]
    fin_cases i <;> fin_cases j <;> simp [tGateMat, tDagGateMat]
  refine LinearIsometryEquiv.ext fun ψ ↦ ?_
  unfold tGate tDagGate finTwoUnitaryGate
  change singleQubitSpaceEquiv.symm
      ((Matrix.UnitaryGroup.toLinearIsometryEquiv
        (⟨tGateMat, tGateMat_mem_unitaryGroup⟩ : Matrix.unitaryGroup (Fin 2) ℂ)).symm
          (singleQubitSpaceEquiv ψ)) =
    singleQubitSpaceEquiv.symm
      ((Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨tDagGateMat, tDagGateMat_mem_unitaryGroup⟩)
        (singleQubitSpaceEquiv ψ))
  congr 1
  rw [← Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply, hinv]

/-- `tGate` is the inverse of `tDagGate`. -/
@[simp] lemma tDagGate_symm : tDagGate.symm = tGate := by
  rw [← tGate_symm, LinearIsometryEquiv.symm_symm]

private def splitBitZeroEquiv {n : ℕ} (i : Fin n) :
    (Fin n → Bool) ≃ Bool × {y : Fin n → Bool // y i = false} where
  toFun x := (x i, ⟨Function.update x i false, Function.update_self i false x⟩)
  invFun p := Function.update p.2.1 i p.1
  left_inv x := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  right_inv p := by
    rcases p with ⟨b, ⟨y, hy⟩⟩
    apply Prod.ext
    · simp
    · apply Subtype.ext
      ext j
      by_cases hj : j = i <;> simp [hj, hy]

private noncomputable def qubitSlice {n : ℕ} (i : Fin n) (ψ : QubitSpace n)
    (y : {y : Fin n → Bool // y i = false}) : QubitSpace 1 :=
  ψ.ofLp y.1 • ket0 + ψ.ofLp (Function.update y.1 i true) • ket1

private lemma qubitSlice_false {n : ℕ} {i : Fin n} (ψ : QubitSpace n)
    (y : {y : Fin n → Bool // y i = false}) :
    (qubitSlice i ψ y).ofLp ![false] = ψ.ofLp y.1 := by
  have h10 : (![false] : Fin 1 → Bool) ≠ ![true] := by decide
  simp [qubitSlice, ket0_def, ket1_def, h10]

private lemma qubitSlice_true {n : ℕ} {i : Fin n} (ψ : QubitSpace n)
    (y : {y : Fin n → Bool // y i = false}) :
    (qubitSlice i ψ y).ofLp ![true] = ψ.ofLp (Function.update y.1 i true) := by
  have h10 : (![true] : Fin 1 → Bool) ≠ ![false] := by decide
  simp [qubitSlice, ket0_def, ket1_def, h10]

private lemma qubit1_eq_slice_eval (q : QubitSpace 1) :
    q = q.ofLp ![false] • ket0 + q.ofLp ![true] • ket1 := by
  ext x
  have hx : x = ![false] ∨ x = ![true] := by
    cases h0 : x 0
    · left; ext j; fin_cases j; exact h0
    · right; ext j; fin_cases j; exact h0
  have h01 : (![false] : Fin 1 → Bool) ≠ ![true] := by decide
  have h10 : (![true] : Fin 1 → Bool) ≠ ![false] := by decide
  rcases hx with rfl | rfl
  · simp [ket0_def, ket1_def, h01]
  · simp [ket0_def, ket1_def, h10]

private noncomputable def applyAtLinear {n : ℕ} (i : Fin n)
    (U : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun x ↦
    (U ket0).ofLp ![x i] * ψ.ofLp (Function.update x i false) +
      (U ket1).ofLp ![x i] * ψ.ofLp (Function.update x i true)
  map_add' φ ψ := by ext x; simp; ring
  map_smul' c ψ := by ext x; simp; ring

private lemma applyAtLinear_eval {n : ℕ} (i : Fin n) (U : QubitSpace 1 →ₗ[ℂ] QubitSpace 1)
    (ψ : QubitSpace n) (y : {y : Fin n → Bool // y i = false}) (b : Bool) :
    (applyAtLinear i U ψ).ofLp (Function.update y.1 i b) =
      (U (qubitSlice i ψ y)).ofLp ![b] := by
  have hf : Function.update (Function.update y.1 i b) i false = y.1 := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [y.2]
    · simp [hj]
  have ht : Function.update (Function.update y.1 i b) i true = Function.update y.1 i true := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  simp only [applyAtLinear, LinearMap.coe_mk, AddHom.coe_mk, Function.update_self, hf, ht,
    qubitSlice, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma applyAtLinear_comp {n : ℕ} (i : Fin n)
    (U V : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) :
    (applyAtLinear i U).comp (applyAtLinear i V) = applyAtLinear i (U.comp V) := by
  refine LinearMap.ext fun ψ ↦ ?_
  ext x
  obtain ⟨⟨b, y⟩, hxy⟩ := (splitBitZeroEquiv i).symm.surjective x
  have hx : x = Function.update y.1 i b := hxy.symm
  rw [hx]
  simp only [LinearMap.comp_apply, applyAtLinear_eval]
  have hslice : qubitSlice i (applyAtLinear i V ψ) y = V (qubitSlice i ψ y) := by
    rw [qubit1_eq_slice_eval (V (qubitSlice i ψ y))]
    unfold qubitSlice
    have hf : Function.update y.1 i false = y.1 := by
      ext j; by_cases hj : j = i <;> simp [hj, y.2]
    rw [← hf, applyAtLinear_eval i V ψ y false, hf, applyAtLinear_eval i V ψ y true]
    rfl
  rw [hslice]

private lemma applyAtLinear_id {n : ℕ} (i : Fin n) :
    applyAtLinear i (LinearMap.id : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) = LinearMap.id := by
  refine LinearMap.ext fun ψ ↦ ?_
  ext x
  cases hx : x i
  · have hup : Function.update x i false = x := by
      ext j; by_cases hj : j = i <;> simp [hj, hx]
    simp [applyAtLinear, hx, ket0_def, ket1_def, hup]
  · have hup : Function.update x i true = x := by
      ext j; by_cases hj : j = i <;> simp [hj, hx]
    simp [applyAtLinear, hx, ket0_def, ket1_def, hup]

private lemma inner_qubit1_sum_bool (u v : QubitSpace 1) :
    ⟪u, v⟫_ℂ = starRingEnd ℂ (u.ofLp ![false]) * v.ofLp ![false] +
      starRingEnd ℂ (u.ofLp ![true]) * v.ofLp ![true] := by
  rw [PiLp.inner_apply]
  have hpair : (Finset.univ : Finset (Fin 1 → Bool)) = {![false], ![true]} := by decide
  have hne : (![false] : Fin 1 → Bool) ≠ ![true] := by decide
  rw [hpair, Finset.sum_pair hne]
  simp
  ring

/-- Lift a single-qubit unitary gate `U : QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1` to act on qubit
`i : Fin n` of `QubitSpace n`. -/
noncomputable def applyAt {n : ℕ} (i : Fin n) (U : QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  LinearEquiv.isometryOfInner
    (LinearEquiv.ofLinearMap (applyAtLinear i U.toLinearMap) (applyAtLinear i U.symm.toLinearMap)
      (by
        rw [applyAtLinear_comp]
        have h : U.toLinearMap.comp U.symm.toLinearMap = LinearMap.id :=
          LinearMap.ext fun x ↦ U.apply_symm_apply x
        rw [h, applyAtLinear_id])
      (by
        rw [applyAtLinear_comp]
        have h : U.symm.toLinearMap.comp U.toLinearMap = LinearMap.id :=
          LinearMap.ext fun x ↦ U.symm_apply_apply x
        rw [h, applyAtLinear_id]))
    (fun φ ψ ↦ by
      have hinner : ∀ (u v : QubitSpace n),
          ⟪u, v⟫_ℂ = ∑ y : {y : Fin n → Bool // y i = false},
            ⟪qubitSlice i u y, qubitSlice i v y⟫_ℂ := by
        intro u v
        rw [PiLp.inner_apply]
        have heq := Fintype.sum_equiv (splitBitZeroEquiv i)
          (fun x ↦ ⟪u.ofLp x, v.ofLp x⟫_ℂ)
          (fun p ↦ ⟪u.ofLp (Function.update p.2.1 i p.1),
            v.ofLp (Function.update p.2.1 i p.1)⟫_ℂ)
          (fun x ↦ by
            simp only [splitBitZeroEquiv, Equiv.coe_fn_mk]
            have hx : Function.update (Function.update x i false) i (x i) = x := by
              ext j; by_cases hj : j = i <;> simp [hj]
            rw [hx])
        rw [heq, Fintype.sum_prod_type, Finset.sum_comm]
        simp only [Fintype.sum_bool]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hyf : Function.update y.1 i false = y.1 := by
          ext j; by_cases hj : j = i <;> simp [hj, y.2]
        rw [inner_qubit1_sum_bool, qubitSlice_false, qubitSlice_false,
          qubitSlice_true, qubitSlice_true, hyf]
        simp
        ring
      change ⟪applyAtLinear i U.toLinearMap φ, applyAtLinear i U.toLinearMap ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ
      rw [hinner (applyAtLinear i U.toLinearMap φ) (applyAtLinear i U.toLinearMap ψ), hinner φ ψ]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hslice : ∀ w : QubitSpace n,
          qubitSlice i (applyAtLinear i U.toLinearMap w) y = U (qubitSlice i w y) := by
        intro w
        rw [qubit1_eq_slice_eval (U (qubitSlice i w y))]
        unfold qubitSlice
        have hyf : Function.update y.1 i false = y.1 := by
          ext j; by_cases hj : j = i <;> simp [hj, y.2]
        rw [← hyf, applyAtLinear_eval i U.toLinearMap w y false, hyf,
          applyAtLinear_eval i U.toLinearMap w y true]
        rfl
      rw [hslice φ, hslice ψ, U.inner_map_map])

private lemma update_false_ne_update_true {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    Function.update x i false ≠ Function.update x i true := by
  intro h
  have := congr_fun h i
  simp at this

/-- Action of `applyAt i U` on a computational basis state `ket x`. -/
lemma applyAt_ket {n : ℕ} (i : Fin n) (U : QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1) (x : Fin n → Bool) :
    applyAt i U (ket x) =
      (U (if x i then ket1 else ket0)).ofLp ![false] • ket (Function.update x i false) +
        (U (if x i then ket1 else ket0)).ofLp ![true] • ket (Function.update x i true) := by
  ext z
  change (applyAtLinear i U.toLinearMap (ket x)).ofLp z = _
  simp only [applyAtLinear, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, ket_apply]
  have hneft := update_false_ne_update_true i x
  by_cases hz : z = Function.update x i (z i)
  · rw [hz]
    have hff : Function.update (Function.update x i (z i)) i false =
        Function.update x i false := by
      ext j; by_cases hj : j = i <;> simp [hj]
    have htt : Function.update (Function.update x i (z i)) i true =
        Function.update x i true := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [Function.update_self, hff, htt]
    have heq_f : (Function.update x i false = x) ↔ (x i = false) := by
      constructor
      · intro h; have := congr_fun h i; simpa using this.symm
      · intro h; ext j; by_cases hj : j = i <;> simp [hj, h]
    have heq_t : (Function.update x i true = x) ↔ (x i = true) := by
      constructor
      · intro h; have := congr_fun h i; simpa using this.symm
      · intro h; ext j; by_cases hj : j = i <;> simp [hj, h]
    cases hxi : x i <;> cases hzi : z i <;>
      simp [hxi, heq_f, heq_t, hneft, hneft.symm]
  · have hzf : z ≠ Function.update x i false := by
      intro h
      apply hz
      have hzi : z i = false := by have := congr_fun h i; simpa using this
      rw [hzi]; exact h
    have hzt : z ≠ Function.update x i true := by
      intro h
      apply hz
      have hzi : z i = true := by have := congr_fun h i; simpa using this
      rw [hzi]; exact h
    have hfx : Function.update z i false ≠ x := by
      intro h
      apply hz
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · have := congr_fun h j; simp [hj] at this; simp [hj, this]
    have htx : Function.update z i true ≠ x := by
      intro h
      apply hz
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · have := congr_fun h j; simp [hj] at this; simp [hj, this]
    simp [hzf, hzt, hfx, htx]

/-- Action of `applyAt i hadamardGate` on `ket x`. -/
@[simp] lemma applyAt_hadamard_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    applyAt i hadamardGate (ket x) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
        (ket (Function.update x i false) +
          (if x i then (-1 : ℂ) else 1) • ket (Function.update x i true)) := by
  rw [applyAt_ket]
  have h01 : (![false] : Fin 1 → Bool) ≠ ![true] := by decide
  have h10 : (![true] : Fin 1 → Bool) ≠ ![false] := by decide
  cases hxi : x i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hadamardGate_ket0]
    simp [ket0_def, ket1_def, h01, h10, smul_add]
  · simp only [↓reduceIte]
    rw [hadamardGate_ket1]
    simp [ket0_def, ket1_def, h01, h10, sub_eq_add_neg, neg_smul]

/-- Action of `applyAt i tGate` on `ket x`. -/
@[simp] lemma applyAt_tGate_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    applyAt i tGate (ket x) = (if x i then tPhase else 1) • ket x := by
  rw [applyAt_ket]
  have h01 : (![false] : Fin 1 → Bool) ≠ ![true] := by decide
  have h10 : (![true] : Fin 1 → Bool) ≠ ![false] := by decide
  cases hxi : x i
  · have hup : Function.update x i false = x := by
      ext j; by_cases hj : j = i <;> simp [hj, hxi]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [tGate_ket0]
    simp [ket0_def, h10, hup]
  · have hup : Function.update x i true = x := by
      ext j; by_cases hj : j = i <;> simp [hj, hxi]
    simp only [↓reduceIte]
    rw [tGate_ket1]
    simp [ket1_def, h01, hup]

/-- Action of `applyAt i tDagGate` on `ket x`. -/
@[simp] lemma applyAt_tDagGate_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    applyAt i tDagGate (ket x) = (if x i then starRingEnd ℂ tPhase else 1) • ket x := by
  rw [applyAt_ket]
  have h01 : (![false] : Fin 1 → Bool) ≠ ![true] := by decide
  have h10 : (![true] : Fin 1 → Bool) ≠ ![false] := by decide
  cases hxi : x i
  · have hup : Function.update x i false = x := by
      ext j; by_cases hj : j = i <;> simp [hj, hxi]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [tDagGate_ket0]
    simp [ket0_def, h10, hup]
  · have hup : Function.update x i true = x := by
      ext j; by_cases hj : j = i <;> simp [hj, hxi]
    simp only [↓reduceIte]
    rw [tDagGate_ket1]
    simp [ket1_def, h01, hup]

/-- Action of `applyAt i xGate` on `ket x`. -/
@[simp] lemma applyAt_xGate_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    applyAt i xGate (ket x) = ket (bitFlip i x) := by
  rw [applyAt_ket]
  have h01 : (![false] : Fin 1 → Bool) ≠ ![true] := by decide
  have h10 : (![true] : Fin 1 → Bool) ≠ ![false] := by decide
  cases hxi : x i
  · have hbf : bitFlip i x = Function.update x i true := by
      ext j; by_cases hj : j = i <;> simp [bitFlip_apply, hj, hxi]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [xGate_ket0]
    simp [ket1_def, h01, hbf]
  · have hbf : bitFlip i x = Function.update x i false := by
      ext j; by_cases hj : j = i <;> simp [bitFlip_apply, hj, hxi]
    simp only [↓reduceIte]
    rw [xGate_ket1]
    simp [ket0_def, h10, hbf]

private lemma eq_sum_smul_ket {n : ℕ} (ψ : QubitSpace n) :
    ψ = ∑ x : Fin n → Bool, ψ.ofLp x • ket x := by
  ext y
  simp [Finset.sum_apply, ket_apply]

/-- Two unitary operators on `QubitSpace n` agreeing on every computational basis ket `ket x`
are equal. -/
lemma linearIsometryEquiv_eq_of_ket {n : ℕ}
    {A B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n} (h : ∀ x : Fin n → Bool, A (ket x) = B (ket x)) :
    A = B := by
  refine LinearIsometryEquiv.ext fun ψ ↦ ?_
  conv_lhs => rw [eq_sum_smul_ket ψ]
  conv_rhs => rw [eq_sum_smul_ket ψ]
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [h x]

end PhaseAndSingleQubitLift

end Papers.arxiv_2411_19072

end
