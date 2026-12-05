module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Azodi, Benjamin Lienhard, Herschel
   A. Rabitz, "Measuring Entanglement by Exploiting its Anti-symmetric Nature", arXiv:2409.17236
   (v1), https://arxiv.org/abs/2409.17236v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17236.FermionicProbes
public import Papers.arxiv_2409_17236.TruncatedEntropy

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Non-Vacuity Witnesses and Concrete Entanglement Calculations

This module provides explicit, non-degenerate bipartite quantum state witnesses verifying all main
identities and bounds across `Defs`, `HigherOrderVolumes`, `FermionicProbes`, `SymmetricMeasures`,
and `TruncatedEntropy`:

- Two-qubit Bell state `bellStateVec` (`|v₂|² = Q̃_M^(2) = P_{Fermion bunching} = 1/4`,
  `S_L = 1/2`, `purity = 1/2`, `H^(2) = S₂ = S_vN = ln 2`) and unentangled product state
  `productStateVec` (`|v₂|² = Q̃_M^(2) = P_{Fermion bunching} = 0`, `purity = 1`).
- Three-level (qutrit-qutrit) entangled state `qutritStateVec` with distinct eigenvalues
  `(1/2, 1/3, 1/6)` (`|v₁|² = 1`, `|v₂|² = Q̃_M^(2) = P_{Fermion bunching} = 11/36`,
  `|v₃|² = 1/36 > 0`, `Re Tr(ρ_M^3) = 1/6`, `S₃ = S_vN`, factorial decay `|v₃|² < 1/3!`, and
  convergence of `S₂`).
- General `d`-level maximally entangled state `maxEntangledState d` (`[NeZero d]`), verifying
  `purity = 1/d`, `S_L = 1 - 1/d`, saturation of `P_{Fermion bunching} = (1/2)(1 - 1/d)`,
  and `H^(α) = H^(2) = S_vN = ln d`.

## Main declarations

- `bellStateVec`, `bellStateVec_isNormalizedState`, `bellStateVec_measures`: maximally entangled
  two-qubit witness.
- `productStateVec`, `productStateVec_isNormalizedState`, `productStateVec_measures`: unentangled
  product-state witness.
- `qutritStateVec`, `qutritStateVec_isNormalizedState`, `qutritStateVec_measures`: non-degenerate
  `n = 3` witness with `|v₃|² = 1/36 > 0` jointly satisfying the higher-order volume, purity,
  fermion-bunching, factorial-decay, and truncated-entropy theorems.
- `maxEntangledState`, `maxEntangledState_isNormalizedState`, `maxEntangledState_measures`:
  `d`-dimensional maximally entangled family verifying general-order Rényi entropy `H^(α) = ln d`
  and saturation of the dimension bound for fermion bunching.

## Source correspondence

- `MainV3.tex` (`arXiv:2409.17236v1`, lines 269–469):
  explicit domain witnesses validating `Q̃_M^(2)`, `|v_r|²`, `Tr(ρ_M^k)`, `H^(α)`, `S_r`, `S_vN`,
  and `P_{Fermion bunching}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_17236

open scoped InnerProductSpace ComplexOrder TensorProduct Matrix Nat

private lemma norm_sq_ofReal_sqrt_inv (c : ℝ) (hc : 0 < c) :
    ‖((Real.sqrt c : ℝ) : ℂ)‖ ^ 2 = c := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg c), Real.sq_sqrt hc.le]

private lemma isHermitian_diagonal_ofReal {ι : Type*} [DecidableEq ι]
    (lam : ι → ℝ) :
    (Matrix.diagonal fun i ↦ (lam i : ℂ)).IsHermitian := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.conjTranspose_apply, hij, eq_comm]

private lemma trace_cfc_diagonal_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (f : ℝ → ℝ) :
    (cfc f (Matrix.diagonal fun i ↦ (lam i : ℂ))).trace = ∑ i : ι, (f (lam i) : ℂ) := by
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (lam i : ℂ)
  have hD : D.IsHermitian := isHermitian_diagonal_ofReal lam
  have heig : ∀ i : ι,
      Matrix.toEuclideanLin D (EuclideanSpace.single i (1 : ℂ)) =
        (lam i : ℂ) • EuclideanSpace.single i (1 : ℂ) := by
    intro i
    ext j
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply, D,
      Matrix.mulVec_diagonal, PiLp.smul_apply, PiLp.ofLp_single, Pi.single_apply, smul_eq_mul]
    split_ifs with h
    · subst h; simp
    · simp
  have hdiag : ∀ i : ι, (cfc f D) i i = (f (lam i) : ℂ) := by
    intro i
    have hcfc := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f (heig i)
    have hcomp := congrArg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp i) hcfc
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply, PiLp.ofLp_single,
      Matrix.mulVec_single_one, Matrix.col_apply, PiLp.smul_apply, smul_eq_mul] using hcomp
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ hdiag i

private lemma vonNeumannEntropy_diagonal_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) :
    (Matrix.diagonal fun i ↦ (lam i : ℂ)).vonNeumannEntropy = ∑ i : ι, Real.negMulLog (lam i) := by
  rw [Matrix.vonNeumannEntropy_def, trace_cfc_diagonal_ofReal, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

section TwoQubitWitnesses

/-- The canonical two-qubit Bell state `(|00⟩ + |11⟩) / √2` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def bellStateVec :
    EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2) :=
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (b 0 ⊗ₜ[ℂ] b 0 + b 1 ⊗ₜ[ℂ] b 1)

private lemma bipartiteCoeff_bellStateVec (j i : Fin 2) :
    bipartiteCoeff (EuclideanSpace.basisFun (Fin 2) ℂ)
        (EuclideanSpace.basisFun (Fin 2) ℂ) bellStateVec j i =
      if j = i then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  change bipartiteCoeff b b bellStateVec j i = _
  rw [bellStateVec, bipartiteCoeff_def, inner_smul_right, inner_add_right,
    TensorProduct.inner_tmul, TensorProduct.inner_tmul,
    b.inner_eq_ite j 0, b.inner_eq_ite i 0,
    b.inner_eq_ite j 1, b.inner_eq_ite i 1]
  fin_cases j <;> fin_cases i <;> simp

/-- `bellStateVec` is a normalized bipartite state (`‖bellStateVec‖ = 1`). -/
theorem bellStateVec_isNormalizedState :
    QuantumInformation.IsNormalizedState bellStateVec := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  rw [isNormalizedState_iff_sum_norm_sq b b]
  simp only [Fin.sum_univ_two, b, bipartiteCoeff_bellStateVec]
  have hsq : ‖((Real.sqrt 2 : ℝ)⁻¹ : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  norm_num [hsq]

/-- Reduced density matrix of `bellStateVec` equals the maximally mixed qubit state
`(2 : ℝ)⁻¹ • 1`. -/
theorem reducedDensityMatrix_bellStateVec :
    let b := EuclideanSpace.basisFun (Fin 2) ℂ
    reducedDensityMatrix b b bellStateVec = (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro b
  ext j₁ j₂
  rw [reducedDensityMatrix_apply, Fin.sum_univ_two]
  dsimp only [b]
  simp only [bipartiteCoeff_bellStateVec]
  fin_cases j₁ <;> fin_cases j₂
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, star_inv₀, RCLike.star_def,
      Complex.conj_ofReal, zero_ne_one, star_zero, mul_zero, add_zero, Matrix.smul_apply,
      Matrix.one_apply_eq, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, mul_one]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  · simp
  · simp
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, star_zero, mul_zero, star_inv₀,
      RCLike.star_def, Complex.conj_ofReal, zero_add, Matrix.smul_apply, Matrix.one_apply_eq,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, mul_one]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num

/-- Complete verification of entanglement measures for `bellStateVec`:
`|v₁|² = 1`, `|v₂|² = Q̃_M^(2) = P_{Fermion bunching} = 1/4`, `purity = 1/2`, `S_L = 1/2`,
`H^(2) = S₂ = S_vN = ln 2`. -/
theorem bellStateVec_measures :
    let b := EuclideanSpace.basisFun (Fin 2) ℂ
    let ρ := reducedDensityMatrix b b bellStateVec
    higherOrderVolumeSq b bellStateVec 1 = 1 ∧
      higherOrderVolumeSq b bellStateVec 2 = 1 / 4 ∧
      entanglementMeasureQ2 b b bellStateVec = 1 / 4 ∧
      fermionBunchingProb b bellStateVec = 1 / 4 ∧
      ρ.purity = 1 / 2 ∧
      ρ.linearEntropy = 1 / 2 ∧
      renyiTwoEntropy ρ = Real.log 2 ∧
      truncatedEntropy (fun l ↦ higherOrderVolumeSq b bellStateVec l) 2 = Real.log 2 ∧
      ρ.vonNeumannEntropy = Real.log 2 := by
  intro b ρ
  have hρ : ρ = (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := reducedDensityMatrix_bellStateVec
  have hpur : ρ.purity = 1 / 2 := by
    rw [hρ]
    simp [one_div]
  have hlin : ρ.linearEntropy = 1 / 2 := by
    rw [Matrix.linearEntropy_def, hpur]
    norm_num
  have hq2 : entanglementMeasureQ2 b b bellStateVec = 1 / 4 := by
    rw [entanglementMeasureQ2_def, hlin]
    norm_num
  have hv1 : higherOrderVolumeSq b bellStateVec 1 = 1 :=
    higherOrderVolumeSq_one_of_isNormalizedState b b bellStateVec_isNormalizedState
  have hv2 : higherOrderVolumeSq b bellStateVec 2 = 1 / 4 := by
    rw [← entanglementMeasureQ2_eq_higherOrderVolumeSq_two b b bellStateVec_isNormalizedState, hq2]
  have hfb : fermionBunchingProb b bellStateVec = 1 / 4 := by
    rw [fermionBunchingProb_eq_entanglementMeasureQ2 b b bellStateVec_isNormalizedState, hq2]
  have hr2 : renyiTwoEntropy ρ = Real.log 2 := by
    rw [renyiTwoEntropy_def, hpur, one_div, Real.log_inv, neg_neg]
  have hvn : ρ.vonNeumannEntropy = Real.log 2 := by
    rw [hρ]
    simpa using Matrix.vonNeumannEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2)
  have hs2 : truncatedEntropy (fun l ↦ higherOrderVolumeSq b bellStateVec l) 2 = Real.log 2 := by
    have hcard := truncatedEntropy_card_eq_vonNeumannEntropy b b bellStateVec_isNormalizedState
    simp only [Fintype.card_fin] at hcard
    exact hcard.trans hvn
  exact ⟨hv1, hv2, hq2, hfb, hpur, hlin, hr2, hs2, hvn⟩

/-- The unentangled two-qubit product state `|0⟩ ⊗ |0⟩` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def productStateVec :
    EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2) :=
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  b 0 ⊗ₜ[ℂ] b 0

/-- `productStateVec` is a normalized bipartite state (`‖productStateVec‖ = 1`). -/
theorem productStateVec_isNormalizedState :
    QuantumInformation.IsNormalizedState productStateVec := by
  rw [QuantumInformation.isNormalizedState_iff]
  simp [productStateVec, TensorProduct.norm_tmul]

/-- Complete verification of entanglement measures for `productStateVec`:
`|v₁|² = 1`, `|v₂|² = Q̃_M^(2) = P_{Fermion bunching} = 0`, `purity = 1`, `S_L = 0`,
`H^(2) = S₂ = S_vN = 0`. -/
theorem productStateVec_measures :
    let b := EuclideanSpace.basisFun (Fin 2) ℂ
    let ρ := reducedDensityMatrix b b productStateVec
    higherOrderVolumeSq b productStateVec 1 = 1 ∧
      higherOrderVolumeSq b productStateVec 2 = 0 ∧
      entanglementMeasureQ2 b b productStateVec = 0 ∧
      fermionBunchingProb b productStateVec = 0 ∧
      ρ.purity = 1 ∧
      ρ.linearEntropy = 0 ∧
      renyiTwoEntropy ρ = 0 ∧
      truncatedEntropy (fun l ↦ higherOrderVolumeSq b productStateVec l) 2 = 0 ∧
      ρ.vonNeumannEntropy = 0 := by
  intro b ρ
  have hfb : fermionBunchingProb b productStateVec = 0 :=
    fermionBunchingProb_tmul_eq_zero b (b 0) (b 0)
  have hq2 : entanglementMeasureQ2 b b productStateVec = 0 := by
    rw [← fermionBunchingProb_eq_entanglementMeasureQ2 b b productStateVec_isNormalizedState, hfb]
  have hv1 : higherOrderVolumeSq b productStateVec 1 = 1 :=
    higherOrderVolumeSq_one_of_isNormalizedState b b productStateVec_isNormalizedState
  have hv2 : higherOrderVolumeSq b productStateVec 2 = 0 := by
    rw [← entanglementMeasureQ2_eq_higherOrderVolumeSq_two b b productStateVec_isNormalizedState,
      hq2]
  have hpur : ρ.purity = 1 :=
    (fermionBunchingProb_eq_zero_iff_purity_eq_one b b productStateVec_isNormalizedState).mp hfb
  have hlin : ρ.linearEntropy = 0 := by
    rw [Matrix.linearEntropy_def, hpur, sub_self]
  have hr2 : renyiTwoEntropy ρ = 0 := by
    rw [renyiTwoEntropy_def, hpur, Real.log_one, neg_zero]
  have hs2 : truncatedEntropy (fun l ↦ higherOrderVolumeSq b productStateVec l) 2 = 0 := by
    rw [truncatedEntropy_two_eq_of_eq_mul_one_sub _ le_rfl zero_le_one (by rw [hv2]; norm_num)]
    simp
  have hvn : ρ.vonNeumannEntropy = 0 := by
    rw [← truncatedEntropy_card_eq_vonNeumannEntropy b b productStateVec_isNormalizedState]
    exact hs2
  exact ⟨hv1, hv2, hq2, hfb, hpur, hlin, hr2, hs2, hvn⟩

end TwoQubitWitnesses

section QutritWitness

/-- The normalized qutrit-qutrit Schmidt state
`√(1/2) |00⟩ + √(1/3) |11⟩ + √(1/6) |22⟩` on `EuclideanSpace ℂ (Fin 3)`, having distinct reduced
density matrix eigenvalues `1/2, 1/3, 1/6`. -/
noncomputable def qutritStateVec :
    EuclideanSpace ℂ (Fin 3) ⊗[ℂ] EuclideanSpace ℂ (Fin 3) :=
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  ((Real.sqrt (1 / 2) : ℝ) : ℂ) • (b 0 ⊗ₜ[ℂ] b 0) +
    ((Real.sqrt (1 / 3) : ℝ) : ℂ) • (b 1 ⊗ₜ[ℂ] b 1) +
    ((Real.sqrt (1 / 6) : ℝ) : ℂ) • (b 2 ⊗ₜ[ℂ] b 2)

private lemma bipartiteCoeff_qutritStateVec (j i : Fin 3) :
    bipartiteCoeff (EuclideanSpace.basisFun (Fin 3) ℂ)
        (EuclideanSpace.basisFun (Fin 3) ℂ) qutritStateVec j i =
      if j = i then
        match j with
        | 0 => ((Real.sqrt (1 / 2) : ℝ) : ℂ)
        | 1 => ((Real.sqrt (1 / 3) : ℝ) : ℂ)
        | 2 => ((Real.sqrt (1 / 6) : ℝ) : ℂ)
      else 0 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  change bipartiteCoeff b b qutritStateVec j i = _
  rw [qutritStateVec, bipartiteCoeff_def, inner_add_right, inner_add_right, inner_smul_right,
    inner_smul_right, inner_smul_right]
  have h00 : ⟪b j ⊗ₜ[ℂ] b i,
      ((EuclideanSpace.basisFun (Fin 3) ℂ) 0) ⊗ₜ[ℂ]
        ((EuclideanSpace.basisFun (Fin 3) ℂ) 0)⟫_ℂ =
      (if j = 0 then (1 : ℂ) else 0) * (if i = 0 then (1 : ℂ) else 0) := by
    change ⟪b j ⊗ₜ[ℂ] b i, b 0 ⊗ₜ[ℂ] b 0⟫_ℂ = _
    rw [TensorProduct.inner_tmul, b.inner_eq_ite j 0, b.inner_eq_ite i 0]
  have h11 : ⟪b j ⊗ₜ[ℂ] b i,
      ((EuclideanSpace.basisFun (Fin 3) ℂ) 1) ⊗ₜ[ℂ]
        ((EuclideanSpace.basisFun (Fin 3) ℂ) 1)⟫_ℂ =
      (if j = 1 then (1 : ℂ) else 0) * (if i = 1 then (1 : ℂ) else 0) := by
    change ⟪b j ⊗ₜ[ℂ] b i, b 1 ⊗ₜ[ℂ] b 1⟫_ℂ = _
    rw [TensorProduct.inner_tmul, b.inner_eq_ite j 1, b.inner_eq_ite i 1]
  have h22 : ⟪b j ⊗ₜ[ℂ] b i,
      ((EuclideanSpace.basisFun (Fin 3) ℂ) 2) ⊗ₜ[ℂ]
        ((EuclideanSpace.basisFun (Fin 3) ℂ) 2)⟫_ℂ =
      (if j = 2 then (1 : ℂ) else 0) * (if i = 2 then (1 : ℂ) else 0) := by
    change ⟪b j ⊗ₜ[ℂ] b i, b 2 ⊗ₜ[ℂ] b 2⟫_ℂ = _
    rw [TensorProduct.inner_tmul, b.inner_eq_ite j 2, b.inner_eq_ite i 2]
  rw [h00, h11, h22]
  fin_cases j <;> fin_cases i <;> simp

/-- `qutritStateVec` is a normalized bipartite state (`‖qutritStateVec‖ = 1`). -/
theorem qutritStateVec_isNormalizedState :
    QuantumInformation.IsNormalizedState qutritStateVec := by
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  rw [isNormalizedState_iff_sum_norm_sq b b]
  simp only [Fin.sum_univ_three, b, bipartiteCoeff_qutritStateVec]
  have h2 := norm_sq_ofReal_sqrt_inv (1 / 2) (by norm_num)
  have h3 := norm_sq_ofReal_sqrt_inv (1 / 3) (by norm_num)
  have h6 := norm_sq_ofReal_sqrt_inv (1 / 6) (by norm_num)
  norm_num [h2, h3, h6]

/-- The reduced density matrix of `qutritStateVec` is `diag(1/2, 1/3, 1/6)`. -/
theorem reducedDensityMatrix_qutritStateVec :
    let b := EuclideanSpace.basisFun (Fin 3) ℂ
    reducedDensityMatrix b b qutritStateVec =
      Matrix.diagonal (fun i : Fin 3 ↦ ((![(1 / 2 : ℝ), 1 / 3, 1 / 6] i : ℝ) : ℂ)) := by
  intro b
  ext j₁ j₂
  rw [reducedDensityMatrix_apply, Fin.sum_univ_three, Matrix.diagonal_apply]
  dsimp only [b]
  simp only [bipartiteCoeff_qutritStateVec]
  fin_cases j₁ <;> fin_cases j₂
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, one_div, Real.sqrt_inv, Complex.ofReal_inv,
      star_inv₀, RCLike.star_def, Complex.conj_ofReal, zero_ne_one, star_zero, mul_zero, add_zero,
      Fin.reduceEq, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero, Complex.ofReal_ofNat]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  · simp
  · simp
  · simp
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, star_zero, mul_zero, one_div,
      Real.sqrt_inv, Complex.ofReal_inv, star_inv₀, RCLike.star_def, Complex.conj_ofReal, zero_add,
      Fin.reduceEq, add_zero, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_one,
      Matrix.cons_val_zero, Complex.ofReal_ofNat]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  · simp
  · simp
  · simp
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, star_zero, mul_zero,
      add_zero, one_div, Real.sqrt_inv, Complex.ofReal_inv, star_inv₀, RCLike.star_def,
      Complex.conj_ofReal, zero_add, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val,
      Complex.ofReal_ofNat]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num

/-- Non-degenerate `n = 3` witness verifying all higher-order volumes (`|v₁|² = 1`, `|v₂|² = 11/36`,
`|v₃|² = 1/36 > 0`), `Q̃_M^(2) = P_{Fermion bunching} = 11/36`, `purity = 7/18`, `S_L = 11/18`,
`Re Tr(ρ_M^3) = 1/6`, `S₃ = S_vN`, factorial decay `|v₃|² < 1/3!`, and convergence of `S₂`. -/
theorem qutritStateVec_measures :
    let b := EuclideanSpace.basisFun (Fin 3) ℂ
    let ρ := reducedDensityMatrix b b qutritStateVec
    ρ.IsDensityMatrix ∧
      higherOrderVolumeSq b qutritStateVec 1 = 1 ∧
      higherOrderVolumeSq b qutritStateVec 2 = 11 / 36 ∧
      higherOrderVolumeSq b qutritStateVec 3 = 1 / 36 ∧
      entanglementMeasureQ2 b b qutritStateVec = 11 / 36 ∧
      fermionBunchingProb b qutritStateVec = 11 / 36 ∧
      ρ.purity = 7 / 18 ∧
      ρ.linearEntropy = 11 / 18 ∧
      RCLike.re (ρ ^ 3).trace = 1 / 6 ∧
      ρ.vonNeumannEntropy =
        (1 / 2 : ℝ) * Real.log 2 + (1 / 3 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 6 ∧
      truncatedEntropy (fun l ↦ higherOrderVolumeSq b qutritStateVec l) 3 = ρ.vonNeumannEntropy ∧
      higherOrderVolumeSq b qutritStateVec 3 < (3! : ℝ)⁻¹ ∧
      Summable
        (fun m ↦ truncatedEntropyTerm (fun l ↦ higherOrderVolumeSq b qutritStateVec l) 2 m) := by
  intro b ρ
  have hdm : ρ.IsDensityMatrix :=
    isDensityMatrix_reducedDensityMatrix b b qutritStateVec_isNormalizedState
  have hρ : ρ = Matrix.diagonal (fun i : Fin 3 ↦ ((![(1 / 2 : ℝ), 1 / 3, 1 / 6] i : ℝ) : ℂ)) :=
    reducedDensityMatrix_qutritStateVec
  have hpur : ρ.purity = 7 / 18 := by
    rw [Matrix.purity_def, hρ, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_three]
    norm_num
  have hlin : ρ.linearEntropy = 11 / 18 := by
    rw [Matrix.linearEntropy_def, hpur]
    norm_num
  have hq2 : entanglementMeasureQ2 b b qutritStateVec = 11 / 36 := by
    rw [entanglementMeasureQ2_def, hlin]
    norm_num
  have hfb : fermionBunchingProb b qutritStateVec = 11 / 36 := by
    rw [fermionBunchingProb_eq_entanglementMeasureQ2 b b qutritStateVec_isNormalizedState, hq2]
  have hv1 : higherOrderVolumeSq b qutritStateVec 1 = 1 :=
    higherOrderVolumeSq_one_of_isNormalizedState b b qutritStateVec_isNormalizedState
  have hv2 : higherOrderVolumeSq b qutritStateVec 2 = 11 / 36 := by
    rw [← entanglementMeasureQ2_eq_higherOrderVolumeSq_two b b qutritStateVec_isNormalizedState,
      hq2]
  have hv3 : higherOrderVolumeSq b qutritStateVec 3 = 1 / 36 := by
    apply Complex.ofReal_injective
    rw [higherOrderVolumeSq_cast_eq_principalMinorSum b b qutritStateVec 3,
      Matrix.principalMinorSum_def]
    have hpow3 : (Finset.univ : Finset (Fin 3)).powersetCard 3 = {Finset.univ} := by
      rw [← Fintype.card_fin 3]
      exact Finset.powersetCard_self Finset.univ
    rw [hpow3, Finset.sum_singleton, Matrix.principalMinor_univ]
    change ρ.det = ((1 / 36 : ℝ) : ℂ)
    rw [hρ, Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num
  have htr3 : RCLike.re (ρ ^ 3).trace = 1 / 6 := by
    have hD3 : ρ ^ 3 =
        Matrix.diagonal (fun i : Fin 3 ↦ ((![(1 / 2 : ℝ), 1 / 3, 1 / 6] i : ℝ) : ℂ) ^ 3) := by
      rw [hρ, Matrix.diagonal_pow]
      rfl
    rw [hD3, Matrix.trace_diagonal, Fin.sum_univ_three]
    norm_num
  have hvn : ρ.vonNeumannEntropy =
      (1 / 2 : ℝ) * Real.log 2 + (1 / 3 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 6 := by
    rw [hρ, vonNeumannEntropy_diagonal_ofReal, Fin.sum_univ_three]
    simp [Real.negMulLog, one_div]
  have hs3 :
      truncatedEntropy (fun l ↦ higherOrderVolumeSq b qutritStateVec l) 3 = ρ.vonNeumannEntropy :=
    truncatedEntropy_card_eq_vonNeumannEntropy b b qutritStateVec_isNormalizedState
  have hfac3 : higherOrderVolumeSq b qutritStateVec 3 < (3! : ℝ)⁻¹ :=
    higherOrderVolumeSq_lt_inv_factorial b b qutritStateVec_isNormalizedState (by omega)
  have hsum2 : Summable
      (fun m ↦ truncatedEntropyTerm (fun l ↦ higherOrderVolumeSq b qutritStateVec l) 2 m) :=
    summable_truncatedEntropyTerm_two b b qutritStateVec_isNormalizedState
  exact ⟨hdm, hv1, hv2, hv3, hq2, hfb, hpur, hlin, htr3, hvn, hs3, hfac3, hsum2⟩

end QutritWitness

section MaximallyEntangledWitness

/-- The `d`-level maximally entangled bipartite state `(1 / √d) ∑ j : Fin d, |j⟩ ⊗ |j⟩` on
`EuclideanSpace ℂ (Fin d)`. -/
noncomputable def maxEntangledState (d : ℕ) :
    EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin d) :=
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  ((Real.sqrt d : ℝ)⁻¹ : ℂ) • ∑ j : Fin d, b j ⊗ₜ[ℂ] b j

private lemma bipartiteCoeff_maxEntangledState (d : ℕ) (j i : Fin d) :
    bipartiteCoeff (EuclideanSpace.basisFun (Fin d) ℂ)
        (EuclideanSpace.basisFun (Fin d) ℂ) (maxEntangledState d) j i =
      if j = i then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0 := by
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  change bipartiteCoeff b b (maxEntangledState d) j i = _
  rw [maxEntangledState, bipartiteCoeff_def, inner_smul_right, inner_sum]
  have hinner : ∀ k : Fin d,
      ⟪b j ⊗ₜ[ℂ] b i, ((EuclideanSpace.basisFun (Fin d) ℂ) k) ⊗ₜ[ℂ]
        ((EuclideanSpace.basisFun (Fin d) ℂ) k)⟫_ℂ =
        (if j = k then (1 : ℂ) else 0) * (if i = k then (1 : ℂ) else 0) := by
    intro k
    change ⟪b j ⊗ₜ[ℂ] b i, b k ⊗ₜ[ℂ] b k⟫_ℂ = _
    rw [TensorProduct.inner_tmul, b.inner_eq_ite j k, b.inner_eq_ite i k]
  simp only [hinner]
  rw [Finset.sum_eq_single j]
  · by_cases hij : j = i
    · subst hij
      simp [← Complex.ofReal_inv]
    · simp [hij, Ne.symm hij]
  · intro k _ hkj
    simp [Ne.symm hkj]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- For `d ≥ 1` (`[NeZero d]`), `maxEntangledState d` is a normalized bipartite state. -/
theorem maxEntangledState_isNormalizedState (d : ℕ) [NeZero d] :
    QuantumInformation.IsNormalizedState (maxEntangledState d) := by
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  rw [isNormalizedState_iff_sum_norm_sq b b]
  have hrow : ∀ j : Fin d,
      ∑ i : Fin d, ‖bipartiteCoeff b b (maxEntangledState d) j i‖ ^ 2 = (d : ℝ)⁻¹ := by
    intro j
    dsimp only [b]
    rw [Finset.sum_eq_single j]
    · rw [bipartiteCoeff_maxEntangledState d j j, ite_eq_left rfl,
        ← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg d)), inv_pow,
        Real.sq_sqrt hd_pos.le]
    · intro i _ hij
      rw [bipartiteCoeff_maxEntangledState d j i, ite_eq_right (Ne.symm hij),
        norm_zero, zero_pow two_ne_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  simp only [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ hd_pos.ne'

/-- Reduced density matrix of `maxEntangledState d` equals the maximally mixed state
`(d : ℝ)⁻¹ • 1`. -/
theorem reducedDensityMatrix_maxEntangledState (d : ℕ) [NeZero d] :
    let b := EuclideanSpace.basisFun (Fin d) ℂ
    reducedDensityMatrix b b (maxEntangledState d) =
      (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  intro b
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hmul : ((Real.sqrt d : ℝ) : ℂ)⁻¹ * star ((Real.sqrt d : ℝ) : ℂ)⁻¹ =
      ((d : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← mul_inv, Real.mul_self_sqrt hd_pos.le, Complex.ofReal_inv]
  ext j₁ j₂
  rw [reducedDensityMatrix_apply]
  dsimp only [b]
  by_cases h12 : j₁ = j₂
  · subst h12
    rw [Finset.sum_eq_single j₁]
    · rw [bipartiteCoeff_maxEntangledState d j₁ j₁, ite_eq_left rfl, hmul, Matrix.smul_apply,
        Matrix.one_apply_eq, Complex.real_smul, mul_one, Complex.ofReal_inv]
    · intro i _ hi
      rw [bipartiteCoeff_maxEntangledState d j₁ i, ite_eq_right (Ne.symm hi), zero_mul]
    · intro hj; exact (hj (Finset.mem_univ j₁)).elim
  · have hzero : ∀ i : Fin d,
        bipartiteCoeff (EuclideanSpace.basisFun (Fin d) ℂ)
            (EuclideanSpace.basisFun (Fin d) ℂ) (maxEntangledState d) j₁ i *
          star (bipartiteCoeff (EuclideanSpace.basisFun (Fin d) ℂ)
            (EuclideanSpace.basisFun (Fin d) ℂ) (maxEntangledState d) j₂ i) = 0 := by
      intro i
      by_cases hi1 : j₁ = i
      · subst hi1
        rw [bipartiteCoeff_maxEntangledState d j₁ j₁, ite_eq_left rfl,
          bipartiteCoeff_maxEntangledState d j₂ j₁, ite_eq_right (Ne.symm h12),
          star_zero, mul_zero]
      · rw [bipartiteCoeff_maxEntangledState d j₁ i, ite_eq_right hi1, zero_mul]
    rw [Finset.sum_eq_zero fun i _ ↦ hzero i]
    simp [Matrix.one_apply_ne h12]

/-- Verification of purity, linear entropy, Rényi entropies `H^(2)` and `H^(α)` (`α ≠ 1`),
von Neumann entropy, and saturation of the fermion-bunching dimension bound on
`maxEntangledState d` (`d ≥ 1`). -/
theorem maxEntangledState_measures (d : ℕ) [NeZero d] :
    let b := EuclideanSpace.basisFun (Fin d) ℂ
    let ρ := reducedDensityMatrix b b (maxEntangledState d)
    ρ.purity = (d : ℝ)⁻¹ ∧
      ρ.linearEntropy = 1 - (d : ℝ)⁻¹ ∧
      fermionBunchingProb b (maxEntangledState d) = (1 / 2 : ℝ) * (1 - (d : ℝ)⁻¹) ∧
      renyiTwoEntropy ρ = Real.log d ∧
      ρ.vonNeumannEntropy = Real.log d ∧
      (∀ α : ℝ, α ≠ 1 → renyiOrderEntropy α ρ = Real.log d) := by
  intro b ρ
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hρ : ρ = (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) :=
    reducedDensityMatrix_maxEntangledState d
  have hpur : ρ.purity = (d : ℝ)⁻¹ := by
    rw [hρ]
    simp
  have hlin : ρ.linearEntropy = 1 - (d : ℝ)⁻¹ := by
    rw [Matrix.linearEntropy_def, hpur]
  have hfb : fermionBunchingProb b (maxEntangledState d) = (1 / 2 : ℝ) * (1 - (d : ℝ)⁻¹) := by
    rw [fermionBunchingProb_eq_half_linearEntropy b b (maxEntangledState_isNormalizedState d), hlin]
  have hr2 : renyiTwoEntropy ρ = Real.log d := by
    rw [renyiTwoEntropy_def, hpur, Real.log_inv, neg_neg]
  have hvn : ρ.vonNeumannEntropy = Real.log d := by
    rw [hρ]
    simpa using Matrix.vonNeumannEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin d)
  have hα : ∀ α : ℝ, α ≠ 1 → renyiOrderEntropy α ρ = Real.log d := by
    intro α hα1
    have halg : ρ = algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (d : ℝ)⁻¹ := by
      rw [hρ, Algebra.algebraMap_eq_smul_one]
    rw [renyiOrderEntropy_def, halg, cfc_algebraMap, Algebra.algebraMap_eq_smul_one,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Complex.real_smul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
    have hpow : (d : ℝ)⁻¹ ^ α * (d : ℝ) = (d : ℝ) ^ (1 - α) := by
      rw [Real.inv_rpow hd_pos.le, ← Real.rpow_neg hd_pos.le]
      conv_lhs => arg 2; rw [← Real.rpow_one (d : ℝ)]
      rw [← Real.rpow_add hd_pos, neg_add_eq_sub]
    rw [hpow, Real.log_rpow hd_pos]
    have hne : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
    field_simp [hne]
  exact ⟨hpur, hlin, hfb, hr2, hvn, hα⟩

end MaximallyEntangledWitness

end Papers.arxiv_2409_17236
