module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Foligno, Bruno Bertini,
   "Entanglement of Disjoint Intervals in Dual-Unitary Circuits: Exact Results",
   arXiv:2408.16750 (v3), https://arxiv.org/abs/2408.16750, DOI:
   https://doi.org/10.22331/q-2025-03-26-1678. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16750.ChargedBlockConvergence
public import Papers.arxiv_2408_16750.ChargedBounds
public import Papers.arxiv_2408_16750.ChargedSaturation
public import Papers.arxiv_2408_16750.ChargedSectorProjection
public import Papers.arxiv_2408_16750.IntermediateCoreDephase
public import Papers.arxiv_2408_16750.IntermediateLightcone
public import Papers.arxiv_2408_16750.StaircaseChannel

/-!
# Finite-Distance Counterexample to Literal Eq. (32) / Theorem 2 for Complex Projectors

This module constructs an explicit `d = 4`, `m = 2` charged dual-unitary circuit
(`Papers.arxiv_2408_16750.erratumGate4`) with complex rank-2 soliton projectors
(`(PR β)ᵀ ≠ PR β`) and evaluates its exact entanglement entropy at `L = 10, l = 1, x = 3, t = 2`
under standard Lean axioms:

* `chargeMutualInfo erratumProj4 erratumProj4 = Real.log 2` (literal untransposed Eq. (32)).
* `bellChargeMutualInfo erratumProj4 erratumProj4 = 0` (exact Bell-pair mutual information).
* `entanglementEntropy erratumGate4 10 1 3 2 = 8 * Real.log 2`, strictly exceeding the literal
  untransposed bound `7 * Real.log 2` (`not_theorem2_literal_chargeMutualInfo`).

## Source correspondence

* Section IV, Eq. (10), Theorem 2,
  and Appendix B, Eqs. (31)–(32) of `arXiv:2408.16750v3`.
-/

public section

namespace Papers.arxiv_2408_16750

open scoped Kronecker Matrix

/-- Unitary `4 × 4` basis matrix whose columns are
`2^{-1/2}(|0⟩ + i|1⟩)`, `|2⟩`, `2^{-1/2}(|0⟩ - i|1⟩)`, and `|3⟩`. -/
noncomputable def erratumBasis4 : Matrix (Fin 4) (Fin 4) ℂ :=
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  !![s, 0, s, 0;
     s * Complex.I, 0, -(s * Complex.I), 0;
     0, 1, 0, 0;
     0, 0, 0, 1]

theorem erratumBasis4_def :
    erratumBasis4 =
      let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      !![s, 0, s, 0;
         s * Complex.I, 0, -(s * Complex.I), 0;
         0, 1, 0, 0;
         0, 0, 0, 1] := by rfl

private lemma inv_sqrt_two_mul_self :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Complex.ofReal_ofNat]

private lemma inv_sqrt_two_sq :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [sq, inv_sqrt_two_mul_self]

/-- `erratumBasis4` is a `4 × 4` unitary matrix. -/
theorem erratumBasis4_mem_unitaryGroup : erratumBasis4 ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, erratumBasis4_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val, RCLike.star_def, map_neg, map_inv₀, map_mul, map_zero,
      Complex.conj_ofReal, Complex.conj_I, ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.one_apply]
  all_goals
    first
    | (norm_num; done)
    | (ring_nf
       first
       | (erw [Complex.I_sq, inv_sqrt_two_sq]; ring_nf)
       | (erw [inv_sqrt_two_sq]; ring_nf))

/-- `erratumBasis4` packaged as an element of `Matrix.unitaryGroup (Fin 4) ℂ`. -/
noncomputable def erratumUnit4 : Matrix.unitaryGroup (Fin 4) ℂ :=
  ⟨erratumBasis4, erratumBasis4_mem_unitaryGroup⟩

theorem erratumUnit4_def : erratumUnit4 = ⟨erratumBasis4, erratumBasis4_mem_unitaryGroup⟩ := by rfl

/-- Complex rank-2 soliton projector family associated with `erratumUnit4`. -/
noncomputable def erratumProj4 : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ :=
  rankTwoProj (m := 2) erratumUnit4

theorem erratumProj4_def : erratumProj4 = rankTwoProj (m := 2) erratumUnit4 := by rfl

/-- Two-qubit self-symmetric dual-unitary block `S · CZ · (H ⊗ H)`. -/
noncomputable def erratumBlock2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  swapGate 2 * czGate2 * (hadamard2 ⊗ₖ hadamard2)

theorem erratumBlock2_def :
    erratumBlock2 = swapGate 2 * czGate2 * (hadamard2 ⊗ₖ hadamard2) := by rfl

/-- Sign-twisted `2 × 2` block family assigning `-erratumBlock2` to sector `(1, 1)` and
`erratumBlock2` to all other sectors. -/
noncomputable def erratumBlocks (α β : Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  if α = 1 ∧ β = 1 then -erratumBlock2 else erratumBlock2

theorem erratumBlocks_def (α β : Fin 2) :
    erratumBlocks α β = if α = 1 ∧ β = 1 then -erratumBlock2 else erratumBlock2 := by rfl

/-- Explicit `d = 4` charged dual-unitary counterexample gate built from `erratumUnit4` and
`erratumBlocks`. -/
noncomputable def erratumGate4 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  blockedGate (m := 2) erratumUnit4 erratumUnit4 erratumBlocks

theorem erratumGate4_def :
    erratumGate4 = blockedGate (m := 2) erratumUnit4 erratumUnit4 erratumBlocks := by rfl

private lemma isDualUnitary_erratumBlock2 : IsDualUnitary erratumBlock2 := by
  rw [erratumBlock2_def, czGate2_def]
  refine (isDualUnitary_swapGate_mul_controlLeftGate fun j ↦ ?_).mul_kronecker
    hadamard2_mem_unitaryGroup hadamard2_mem_unitaryGroup
  fin_cases j
  · exact one_mem _
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma isDualUnitary_erratumBlocks (α β : Fin 2) : IsDualUnitary (erratumBlocks α β) := by
  rw [erratumBlocks_def]; split_ifs
  · have hneg : -erratumBlock2 =
        ((-(1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * erratumBlock2 := by
      ext ⟨a, b⟩ ⟨c, e⟩
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
    have hneg_u : -(1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      simp
    rw [hneg]
    exact isDualUnitary_erratumBlock2.kronecker_mul hneg_u (one_mem _)
  · exact isDualUnitary_erratumBlock2

/-- `erratumGate4` is a charged dual-unitary gate for the complex rank-2 projector family
`erratumProj4`. -/
theorem isChargedDualUnitary_erratumGate4 :
    IsChargedDualUnitary erratumGate4 erratumProj4 erratumProj4 := by
  rw [erratumGate4_def, erratumProj4_def]
  exact isChargedDualUnitary_blockedGate (m := 2) erratumUnit4 erratumUnit4
    isDualUnitary_erratumBlocks

/-- Every charge sector of `erratumProj4` has dimension `2`. -/
theorem chargeDim_erratumProj4 (α : Fin 2) : chargeDim erratumProj4 α = 2 := by
  rw [erratumProj4_def]; exact chargeDim_rankTwoProj (m := 2) erratumUnit4 α

/-- Literal Eq. (32) mutual information `chargeMutualInfo erratumProj4 erratumProj4 = log 2`. -/
theorem chargeMutualInfo_erratumProj4 :
    chargeMutualInfo erratumProj4 erratumProj4 = Real.log 2 := by
  have hP := isCompleteProjSet_rankTwoProj (m := 2) erratumUnit4
  have hjoint : ∀ α β : Fin 2,
      chargeJointProb erratumProj4 erratumProj4 α β = if α = β then (2 : ℝ)⁻¹ else 0 := by
    intro α β
    rw [chargeJointProb_def, erratumProj4_def]
    by_cases h : α = β
    · subst h
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc, hP.mul_self α, ← chargeDim_def,
        chargeDim_rankTwoProj]; norm_num
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h, hP.mul_eq_zero_of_ne h, Matrix.trace_zero,
        map_zero, zero_div]
  have hmarg : ∀ α : Fin 2, chargeMarginal erratumProj4 α = (2 : ℝ)⁻¹ := fun α ↦ by
    rw [chargeMarginal_def, chargeDim_erratumProj4]; norm_num
  rw [chargeMutualInfo_def]
  simp only [Fin.sum_univ_two, hjoint, hmarg, ↓reduceIte, Fin.reduceEq, zero_mul, add_zero,
    zero_add, Real.log_inv]
  ring

private lemma chargeBasisEquiv_two_val :
    chargeBasisEquiv 2 (0, 0) = (0 : Fin 4) ∧
    chargeBasisEquiv 2 (0, 1) = (1 : Fin 4) ∧
    chargeBasisEquiv 2 (1, 0) = (2 : Fin 4) ∧
    chargeBasisEquiv 2 (1, 1) = (3 : Fin 4) := by
  simp only [chargeBasisEquiv_def]
  decide

private lemma erratumProj4_zero_eq :
    erratumProj4 0 = !![(2 : ℂ)⁻¹, -(2 : ℂ)⁻¹ * Complex.I, 0, 0;
                        (2 : ℂ)⁻¹ * Complex.I, (2 : ℂ)⁻¹, 0, 0;
                        0, 0, 1, 0;
                        0, 0, 0, 0] := by
  ext i j
  rw [erratumProj4_def, rankTwoProj_apply, erratumUnit4_def]
  change (∑ k : Fin 2, erratumBasis4 i (chargeBasisEquiv 2 (0, k)) *
      star (erratumBasis4 j (chargeBasisEquiv 2 (0, k)))) = _
  rw [Fin.sum_univ_two, chargeBasisEquiv_two_val.1, chargeBasisEquiv_two_val.2.1, erratumBasis4_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, star_inv₀, star_mul', star_zero, RCLike.star_def,
      Complex.conj_ofReal, Complex.conj_I, Fin.isValue, Fin.zero_eta, Fin.mk_one]
  all_goals
    first
    | (norm_num; done)
    | (ring_nf
       first
       | (erw [Complex.I_sq, inv_sqrt_two_sq]; ring_nf)
       | (erw [inv_sqrt_two_sq]; ring_nf))

private lemma erratumProj4_one_eq :
    erratumProj4 1 = !![(2 : ℂ)⁻¹, (2 : ℂ)⁻¹ * Complex.I, 0, 0;
                        -(2 : ℂ)⁻¹ * Complex.I, (2 : ℂ)⁻¹, 0, 0;
                        0, 0, 0, 0;
                        0, 0, 0, 1] := by
  ext i j
  rw [erratumProj4_def, rankTwoProj_apply, erratumUnit4_def]
  change (∑ k : Fin 2, erratumBasis4 i (chargeBasisEquiv 2 (1, k)) *
      star (erratumBasis4 j (chargeBasisEquiv 2 (1, k)))) = _
  rw [Fin.sum_univ_two, chargeBasisEquiv_two_val.2.2.1, chargeBasisEquiv_two_val.2.2.2,
    erratumBasis4_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val, RCLike.star_def, map_neg, map_inv₀, map_mul,
      map_zero, Complex.conj_ofReal, Complex.conj_I, Fin.isValue, Fin.zero_eta, Fin.mk_one]
  all_goals
    first
    | (norm_num; done)
    | (ring_nf
       first
       | (erw [Complex.I_sq, inv_sqrt_two_sq]; ring_nf)
       | (erw [inv_sqrt_two_sq]; ring_nf))

private lemma bellChargeJointProb_erratumProj4 (α β : Fin 2) :
    bellChargeJointProb erratumProj4 erratumProj4 α β = (4 : ℝ)⁻¹ := by
  rw [bellChargeJointProb_def, chargeJointProb_def]
  have htr : (erratumProj4 α * (erratumProj4 β)ᵀ).trace = 1 := by
    rw [Matrix.trace]
    fin_cases α <;> fin_cases β <;>
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        erratumProj4_zero_eq, erratumProj4_one_eq, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
        Fin.isValue, Fin.zero_eta, Fin.mk_one] <;>
      (ring_nf; norm_num [Complex.I_sq])
  rw [htr]; norm_num

/-- The true Bell-pair charge mutual information vanishes for `erratumProj4`. -/
theorem bellChargeMutualInfo_erratumProj4 :
    bellChargeMutualInfo erratumProj4 erratumProj4 = 0 := by
  have hmarg : ∀ α : Fin 2, chargeMarginal erratumProj4 α = (2 : ℝ)⁻¹ := fun α ↦ by
    rw [chargeMarginal_def, chargeDim_erratumProj4]; norm_num
  have hcj : ∀ α β : Fin 2,
      chargeJointProb erratumProj4 (fun k ↦ (erratumProj4 k)ᵀ) α β = (4 : ℝ)⁻¹ := fun α β ↦ by
    rw [← bellChargeJointProb_def]; exact bellChargeJointProb_erratumProj4 α β
  rw [bellChargeMutualInfo_def, chargeMutualInfo_def]
  simp only [Fin.sum_univ_two, hcj, chargeMarginal_transpose, hmarg]
  have hlog4 : Real.log ((4 : ℝ)⁻¹) = 2 * Real.log ((2 : ℝ)⁻¹) := by
    rw [show (4 : ℝ)⁻¹ = ((2 : ℝ)⁻¹) ^ 2 by norm_num, Real.log_pow]; ring
  rw [hlog4]; ring

private lemma erratumBlock2_apply (a i j c : Fin 2) :
    erratumBlock2 (a, i) (j, c) =
      (2 : ℂ)⁻¹ * (if i = 1 ∧ a = 1 then -1 else 1) *
        (if i = 1 ∧ j = 1 then -1 else 1) * (if a = 1 ∧ c = 1 then -1 else 1) := by
  rw [erratumBlock2_def]
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  fin_cases a <;> fin_cases i <;> fin_cases j <;> fin_cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, swapGate_def, czGate2_def,
      hadamard2_def, Matrix.kroneckerMap_apply, controlLeftGate_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      and_self, and_true, true_and, and_false, false_and, ↓reduceIte, mul_one, mul_zero,
      zero_mul, add_zero, zero_add, mul_neg, neg_mul, neg_neg] <;>
    (ring_nf; norm_num [hsq, inv_sqrt_two_mul_self, inv_sqrt_two_sq])

private lemma swapGate_mul_erratumBlock2_mul_swapGate :
    swapGate 2 * erratumBlock2 * swapGate 2 = erratumBlock2 := by
  ext ⟨a, i⟩ ⟨j, c⟩
  rw [mul_swapGate_apply, swapGate_mul_apply]
  change erratumBlock2 (i, a) (c, j) = erratumBlock2 (a, i) (j, c)
  rw [erratumBlock2_apply, erratumBlock2_apply]
  by_cases ha : a = 1 <;> by_cases hi : i = 1 <;> by_cases hj : j = 1 <;> by_cases hc : c = 1 <;>
    simp [ha, hi, hj, hc]

private lemma swapGate_mul_erratumGate4_mul_swapGate :
    swapGate 4 * erratumGate4 * swapGate 4 = erratumGate4 := by
  change swapGate (2 * 2) * erratumGate4 * swapGate (2 * 2) = erratumGate4
  rw [erratumGate4_def, swapGate_mul_blockedGate_mul_swapGate]
  congr 1; funext α β
  rw [erratumBlocks_def, erratumBlocks_def]
  by_cases h : α = 1 ∧ β = 1
  · simp [h, swapGate_mul_erratumBlock2_mul_swapGate]
  · have h' : ¬ (β = 1 ∧ α = 1) := fun hc ↦ h ⟨hc.2, hc.1⟩
    simp [h, h', swapGate_mul_erratumBlock2_mul_swapGate]

private lemma leftTransferMatrix_blockedGate_one_one_erratumBlocks_one_apply
    (σ τ : Fin 1 → FoldedSite 4) :
    ((4 : ℂ)⁻¹ • leftTransferMatrix (blockedGate (m := 2) 1 1 erratumBlocks) 1) σ τ =
      let a := (chargeBasisEquiv 2).symm (σ 0).1
      let b := (chargeBasisEquiv 2).symm (σ 0).2
      let c := (chargeBasisEquiv 2).symm (τ 0).1
      let e := (chargeBasisEquiv 2).symm (τ 0).2
      if a.1 = b.1 ∧ a.1 = c.1 ∧ a.1 = e.1 ∧ a.2 = b.2 then
        (2 : ℂ)⁻¹ * (if a.2 = 1 ∧ c.2 ≠ e.2 then -1 else 1)
      else 0 := by
  set a := (chargeBasisEquiv 2).symm (σ 0).1
  set b := (chargeBasisEquiv 2).symm (σ 0).2
  set c := (chargeBasisEquiv 2).symm (τ 0).1
  set e := (chargeBasisEquiv 2).symm (τ 0).2
  simp only [Matrix.smul_apply, smul_eq_mul, leftTransferMatrix_apply, Fin.prod_univ_one]
  let eW : (Fin 2 → FoldedSite 4) ≃ FoldedSite 4 × FoldedSite 4 :=
    { toFun := fun w ↦ (w 0, w 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun w ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← eW.symm.sum_comp, Fintype.sum_prod_type]
  have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
  simp only [eW, Equiv.coe_fn_symm_mk, hlast, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.castSucc_zero, Fin.succ_zero_eq_one, bulletVec_apply, foldedGate_apply]
  have hdiag : ∀ w₁ : FoldedSite 4,
      (∑ w₂ : FoldedSite 4,
        (if w₁.1 = w₁.2 then (1 : ℂ) else 0) *
          (blockedGate 1 1 erratumBlocks ((σ 0).1, w₁.1) (w₂.1, (τ 0).1) *
            star (blockedGate 1 1 erratumBlocks ((σ 0).2, w₁.2) (w₂.2, (τ 0).2))) *
          if w₂.1 = w₂.2 then 1 else 0) =
      if w₁.1 = w₁.2 then
        ∑ j : Fin 4,
          blockedGate 1 1 erratumBlocks ((σ 0).1, w₁.1) (j, (τ 0).1) *
            star (blockedGate 1 1 erratumBlocks ((σ 0).2, w₁.1) (j, (τ 0).2))
      else 0 := fun w₁ ↦ by
    by_cases hw1 : w₁.1 = w₁.2
    · simp only [hw1, ↓reduceIte, one_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.sum_eq_single j₁ (fun j₂ _ hj₂ ↦ by simp [Ne.symm hj₂]) (by simp)]
      simp
    · simp [hw1]
  simp_rw [hdiag]
  rw [Fintype.sum_prod_type]
  have hsum1 : (∑ i₁ : Fin 4, ∑ i₂ : Fin 4,
      if i₁ = i₂ then
        ∑ j : Fin 4,
          blockedGate 1 1 erratumBlocks ((σ 0).1, i₁) (j, (τ 0).1) *
            star (blockedGate 1 1 erratumBlocks ((σ 0).2, i₁) (j, (τ 0).2))
      else 0) =
    ∑ i : Fin 4, ∑ j : Fin 4,
      blockedGate 1 1 erratumBlocks ((σ 0).1, i) (j, (τ 0).1) *
        star (blockedGate 1 1 erratumBlocks ((σ 0).2, i) (j, (τ 0).2)) := by
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_eq_single i₁ (fun i₂ _ hi₂ ↦ by simp [Ne.symm hi₂]) (by simp)]
    simp
  rw [hsum1, ← (chargeBasisEquiv 2).sum_comp, Fintype.sum_prod_type]
  simp_rw [← (chargeBasisEquiv 2).sum_comp, Fintype.sum_prod_type, blockedGate_one_one_apply,
    Equiv.symm_apply_apply]
  have hinner : ∀ (ι i' : Fin 2),
      (∑ x : Fin 2, ∑ x_1 : Fin 2,
        (if ((chargeBasisEquiv 2).symm (σ 0).1).1 = ((chargeBasisEquiv 2).symm (τ 0).1).1 ∧
          ι = x then
            erratumBlocks x ((chargeBasisEquiv 2).symm (τ 0).1).1
              (((chargeBasisEquiv 2).symm (σ 0).1).2, i')
              (x_1, ((chargeBasisEquiv 2).symm (τ 0).1).2) else 0) *
        star (if ((chargeBasisEquiv 2).symm (σ 0).2).1 = ((chargeBasisEquiv 2).symm (τ 0).2).1 ∧
          ι = x then
            erratumBlocks x ((chargeBasisEquiv 2).symm (τ 0).2).1
              (((chargeBasisEquiv 2).symm (σ 0).2).2, i')
              (x_1, ((chargeBasisEquiv 2).symm (τ 0).2).2) else 0)) =
      if a.1 = c.1 ∧ b.1 = e.1 then
        ∑ j' : Fin 2,
          erratumBlocks ι c.1 (a.2, i') (j', c.2) *
            star (erratumBlocks ι e.1 (b.2, i') (j', e.2))
      else 0 := fun ι i' ↦ by
    rw [Finset.sum_eq_single ι (fun γ _ hγ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [Ne.symm hγ]) (by simp)]
    change (∑ j' : Fin 2,
        (if a.1 = c.1 ∧ ι = ι then erratumBlocks ι c.1 (a.2, i') (j', c.2) else 0) *
        star (if b.1 = e.1 ∧ ι = ι then erratumBlocks ι e.1 (b.2, i') (j', e.2) else 0)) = _
    by_cases h1 : a.1 = c.1 ∧ b.1 = e.1
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      by_cases ha : a.1 = c.1
      · have hb : b.1 ≠ e.1 := fun hb ↦ h1 ⟨ha, hb⟩
        simp [hb]
      · simp [ha]
  simp_rw [hinner]
  by_cases hac : a.1 = c.1 ∧ b.1 = e.1
  · simp only [hac, ↓reduceIte, and_self]
    have hblock_sum : (∑ i' : Fin 2, ∑ j' : Fin 2,
          erratumBlock2 (a.2, i') (j', c.2) * star (erratumBlock2 (b.2, i') (j', e.2))) =
        if a.2 = b.2 then (if a.2 = 1 ∧ c.2 ≠ e.2 then -1 else 1) else 0 := by
      rcases (by omega : a.2 = 0 ∨ a.2 = 1) with ha2 | ha2 <;>
        rcases (by omega : b.2 = 0 ∨ b.2 = 1) with hb2 | hb2 <;>
        rcases (by omega : c.2 = 0 ∨ c.2 = 1) with hc2 | hc2 <;>
        rcases (by omega : e.2 = 0 ∨ e.2 = 1) with he2 | he2 <;>
        (simp only [Fin.sum_univ_two, erratumBlock2_apply, ha2, hb2, hc2, he2]; norm_num)
    have hsign : ∀ ι : Fin 2,
        (∑ i' : Fin 2, ∑ j' : Fin 2,
          erratumBlocks ι c.1 (a.2, i') (j', c.2) *
            star (erratumBlocks ι e.1 (b.2, i') (j', e.2))) =
        (if ι = 1 ∧ c.1 = 1 then (-1 : ℂ) else 1) *
          (if ι = 1 ∧ e.1 = 1 then (-1 : ℂ) else 1) *
          (if a.2 = b.2 then (if a.2 = 1 ∧ c.2 ≠ e.2 then -1 else 1) else 0) := fun ι ↦ by
      rw [← hblock_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [erratumBlocks_def, erratumBlocks_def]
      split_ifs with hc he <;>
        simp only [Matrix.neg_apply, star_neg, mul_neg, neg_mul, neg_neg, mul_one, one_mul]
    simp_rw [hsign]
    rw [← Finset.sum_mul, Fin.sum_univ_two]
    by_cases hab : a.1 = b.1
    · have hce : c.1 = e.1 := by rw [← hac.1, hab, hac.2]
      have hsq : (if (1 : Fin 2) = 1 ∧ e.1 = 1 then (-1 : ℂ) else 1) *
          (if (1 : Fin 2) = 1 ∧ e.1 = 1 then (-1 : ℂ) else 1) = 1 := by split_ifs <;> norm_num
      have h0 : (if (0 : Fin 2) = 1 ∧ e.1 = 1 then (-1 : ℂ) else 1) *
          (if (0 : Fin 2) = 1 ∧ e.1 = 1 then (-1 : ℂ) else 1) = 1 := by simp
      rw [hce, h0, hsq]
      by_cases ha2 : a.2 = b.2
      · simp only [ha2, true_and, ↓reduceIte]
        split_ifs <;> norm_num
      · simp only [ha2, and_false, ↓reduceIte]
        norm_num
    · have hce : c.1 ≠ e.1 := fun hce ↦ hab (by rw [hac.1, hce, ← hac.2])
      have hcond : ¬ (c.1 = e.1 ∧ True ∧ c.1 = e.1 ∧ a.2 = b.2) := fun h ↦ hce h.1
      simp only [hcond, ↓reduceIte]
      rcases (by omega : c.1 = 0 ∨ c.1 = 1) with hc1 | hc1 <;>
        rcases (by omega : e.1 = 0 ∨ e.1 = 1) with he1 | he1 <;>
        simp only [hc1, he1] at hce ⊢ <;>
        try exact absurd rfl hce
      all_goals norm_num
  · have hcond : ¬ (a.1 = b.1 ∧ a.1 = c.1 ∧ a.1 = e.1 ∧ a.2 = b.2) :=
      fun h ↦ hac ⟨h.2.1, h.1.symm.trans h.2.2.1⟩
    simp [hac, hcond]

private lemma leftTransferMatrix_blockedGate_one_one_erratumBlocks_one_sq :
    (((4 : ℂ)⁻¹ • leftTransferMatrix (blockedGate (m := 2) 1 1 erratumBlocks) 1) ^ 2) =
      Matrix.piKronecker fun _ : Fin 1 ↦
        foldedDephase (rankTwoProj (m := 2) (1 : Matrix.unitaryGroup (Fin 4) ℂ)) := by
  ext σ τ
  rw [sq, Matrix.mul_apply]
  have hpi : (Matrix.piKronecker fun _ : Fin 1 ↦
      foldedDephase (rankTwoProj (m := 2) (1 : Matrix.unitaryGroup (Fin 4) ℂ))) σ τ =
      let a := (chargeBasisEquiv 2).symm (σ 0).1
      let b := (chargeBasisEquiv 2).symm (σ 0).2
      let c := (chargeBasisEquiv 2).symm (τ 0).1
      let e := (chargeBasisEquiv 2).symm (τ 0).2
      if a.1 = b.1 ∧ a.1 = c.1 ∧ a.1 = e.1 ∧ a.2 = b.2 ∧ c.2 = e.2 then (2 : ℂ)⁻¹ else 0 := by
    simp only [Matrix.piKronecker_apply, Fin.prod_univ_one,
      foldedDephase_rankTwoProj_one_apply]
    have hσ_iff : (σ 0).1 = (σ 0).2 ↔
        ((chargeBasisEquiv 2).symm (σ 0).1).1 = ((chargeBasisEquiv 2).symm (σ 0).2).1 ∧
        ((chargeBasisEquiv 2).symm (σ 0).1).2 = ((chargeBasisEquiv 2).symm (σ 0).2).2 := by
      rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
    have hτ_iff : (τ 0).1 = (τ 0).2 ↔
        ((chargeBasisEquiv 2).symm (τ 0).1).1 = ((chargeBasisEquiv 2).symm (τ 0).2).1 ∧
        ((chargeBasisEquiv 2).symm (τ 0).1).2 = ((chargeBasisEquiv 2).symm (τ 0).2).2 := by
      rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
    split_ifs with hL hR hR
    · rfl
    · exfalso; apply hR
      rcases hσ_iff.mp hL.1 with ⟨h1, h4⟩
      rcases hτ_iff.mp hL.2.1 with ⟨h3, h5⟩
      exact ⟨h1, hL.2.2, hL.2.2.trans h3, h4, h5⟩
    · exfalso; apply hL
      rcases hR with ⟨h1, h2, h3, h4, h5⟩
      exact ⟨hσ_iff.mpr ⟨h1, h4⟩, hτ_iff.mpr ⟨h2.symm.trans h3, h5⟩, h2⟩
    · rfl
  rw [hpi]
  let eS : (Fin 1 → FoldedSite 4) ≃ (Fin 2 × Fin 2) × (Fin 2 × Fin 2) :=
    (Equiv.funUnique (Fin 1) (FoldedSite 4)).trans
      (Equiv.prodCongr (chargeBasisEquiv 2).symm (chargeBasisEquiv 2).symm)
  rw [← eS.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [leftTransferMatrix_blockedGate_one_one_erratumBlocks_one_apply]
  have hval : ∀ x y : Fin 2 × Fin 2,
      (chargeBasisEquiv 2).symm ((eS.symm (x, y) 0).1) = x ∧
      (chargeBasisEquiv 2).symm ((eS.symm (x, y) 0).2) = y := fun x y ↦ by
    simp [eS, Equiv.funUnique]
  simp_rw [fun x y ↦ (hval x y).1, fun x y ↦ (hval x y).2]
  generalize (chargeBasisEquiv 2).symm (σ 0).1 = a
  generalize (chargeBasisEquiv 2).symm (σ 0).2 = b
  generalize (chargeBasisEquiv 2).symm (τ 0).1 = c
  generalize (chargeBasisEquiv 2).symm (τ 0).2 = e
  by_cases hab : a.1 = b.1 ∧ a.1 = c.1 ∧ a.1 = e.1 ∧ a.2 = b.2
  · rcases hab with ⟨h1, h2, h3, h4⟩
    have hbc : b.1 = c.1 := h1.symm.trans h2
    have hce1 : c.1 = e.1 := h2.symm.trans h3
    have hsum : (∑ x₁ : Fin 2, ∑ x₂ : Fin 2, ∑ y : Fin 2 × Fin 2,
          (if a.1 = b.1 ∧ a.1 = x₁ ∧ a.1 = y.1 ∧ a.2 = b.2 then
              (2 : ℂ)⁻¹ * (if a.2 = 1 ∧ x₂ ≠ y.2 then -1 else 1) else 0) *
          (if x₁ = y.1 ∧ x₁ = c.1 ∧ x₁ = e.1 ∧ x₂ = y.2 then
              (2 : ℂ)⁻¹ * (if x₂ = 1 ∧ c.2 ≠ e.2 then -1 else 1) else 0)) =
        ∑ x₂ : Fin 2, ((2 : ℂ)⁻¹ * 1) *
          ((2 : ℂ)⁻¹ * (if x₂ = 1 ∧ c.2 ≠ e.2 then -1 else 1)) := by
      rw [Finset.sum_eq_single a.1 (fun x₁ _ hx₁ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hx₁]) (by simp)]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [Finset.sum_eq_single (a.1, x₂) (fun y _ hy ↦ by
        by_cases h : a.1 = y.1 ∧ x₂ = y.2
        · exact absurd (Prod.ext h.1.symm h.2.symm : y = (a.1, x₂)) hy
        · by_cases hy1 : a.1 = y.1
          · have hy2 : x₂ ≠ y.2 := fun hy2 ↦ h ⟨hy1, hy2⟩
            simp [hy2]
          · simp [hy1]) (by simp)]
      simp only [h1, hbc, hce1, h4, and_self, ↓reduceIte, ne_eq, not_true_eq_false, and_false]
    rw [hsum, Fin.sum_univ_two]
    by_cases hce : c.2 = e.2
    · simp only [h1, hbc, hce1, h4, hce, and_self, ↓reduceIte, ne_eq, not_true_eq_false,
        and_false, Fin.reduceEq]
      norm_num
    · simp only [hce, and_false, ↓reduceIte, ne_eq, not_false_eq_true, and_true, Fin.reduceEq]
      norm_num
  · have hcond : ¬ (a.1 = b.1 ∧ a.1 = c.1 ∧ a.1 = e.1 ∧ a.2 = b.2 ∧ c.2 = e.2) :=
      fun h ↦ hab ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    simp only [hcond, ↓reduceIte]
    refine Finset.sum_eq_zero fun x₁ _ ↦ Finset.sum_eq_zero fun x₂ _ ↦
      Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases h1 : a.1 = b.1 ∧ a.1 = x₁ ∧ a.1 = y.1 ∧ a.2 = b.2
    · have h2 : ¬ (x₁ = y.1 ∧ x₁ = c.1 ∧ x₁ = e.1 ∧ x₂ = y.2) := fun h2 ↦
        hab ⟨h1.1, h1.2.1.trans h2.2.1, h1.2.1.trans h2.2.2.1, h1.2.2.2⟩
      simp [h2]
    · simp [h1]

/-- Exact 3-step collapse of the left transfer matrix of `erratumGate4` to the folded soliton
dephasing projector. -/
theorem leftTransferMatrix_erratumGate4_one_pow_three :
    ((4 : ℂ)⁻¹ • leftTransferMatrix erratumGate4 1) ^ 3 =
      Matrix.piKronecker fun _ : Fin 1 ↦ foldedDephase erratumProj4 := by
  let K : Matrix (Fin 1 → FoldedSite 4) (Fin 1 → FoldedSite 4) ℂ :=
    Matrix.piKronecker fun _ : Fin 1 ↦ foldedSingle (erratumUnit4 : Matrix (Fin 4) (Fin 4) ℂ)
  have hKu : K ∈ Matrix.unitaryGroup (Fin 1 → FoldedSite 4) ℂ :=
    Matrix.piKronecker_mem_unitaryGroup fun _ ↦ foldedSingle_mem_unitaryGroup erratumUnit4.2
  have hKK : Kᴴ * K = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hKu
  set T₁ := (4 : ℂ)⁻¹ • leftTransferMatrix (blockedGate (m := 2) 1 1 erratumBlocks) 1
  have hconjT : (4 : ℂ)⁻¹ • leftTransferMatrix erratumGate4 1 = K * T₁ * Kᴴ := by
    rw [erratumGate4_def, conj_basis_leftTransferMatrix_blockedGate]
    simp only [K, T₁, Matrix.mul_smul, Matrix.smul_mul]
  have hpow3 : ((4 : ℂ)⁻¹ • leftTransferMatrix erratumGate4 1) ^ 3 = K * T₁ ^ 3 * Kᴴ := by
    rw [hconjT, pow_succ, pow_succ, pow_one]
    calc K * T₁ * Kᴴ * (K * T₁ * Kᴴ) * (K * T₁ * Kᴴ)
        = K * T₁ * (Kᴴ * K) * T₁ * (Kᴴ * K) * T₁ * Kᴴ := by simp only [Matrix.mul_assoc]
      _ = K * (T₁ * T₁ * T₁) * Kᴴ := by rw [hKK]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = K * T₁ ^ 3 * Kᴴ := by rw [pow_succ, pow_succ, pow_one]
  have hcube1 : T₁ ^ 3 =
      Matrix.piKronecker fun _ : Fin 1 ↦
        foldedDephase (rankTwoProj (m := 2) (1 : Matrix.unitaryGroup (Fin 4) ℂ)) := by
    rw [pow_succ', leftTransferMatrix_blockedGate_one_one_erratumBlocks_one_sq]
    dsimp only [T₁]
    rw [Matrix.smul_mul]
    have hfix := (leftTransferMatrix_blockedGate_mul_dephase (m := 2)
      (1 : Matrix.unitaryGroup (Fin 4) ℂ) (1 : Matrix.unitaryGroup (Fin 4) ℂ)
      isDualUnitary_erratumBlocks 1).1
    rw [hfix, smul_smul]; norm_num
  rw [hpow3, hcube1]
  simp only [K, erratumProj4_def, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
  congr 1; funext _
  rw [foldedDephase_rankTwoProj (m := 2) erratumUnit4]

/-- Exact 3-step collapse of the right transfer matrix of `erratumGate4` to the folded soliton
dephasing projector. -/
theorem rightTransferMatrix_erratumGate4_one_pow_three :
    ((4 : ℂ)⁻¹ • rightTransferMatrix erratumGate4 1) ^ 3 =
      Matrix.piKronecker fun _ : Fin 1 ↦ foldedDephase erratumProj4 := by
  rw [rightTransferMatrix_def, swapGate_mul_erratumGate4_mul_swapGate]
  exact leftTransferMatrix_erratumGate4_one_pow_three

/-- Action of the 3-step bipartite transfer map of `erratumGate4` on a single-site Bell pair
yields the maximally mixed state `(1/4 • 1) ⊗ (1/4 • 1)`. -/
theorem bipartiteMap_erratumGate4_bellPair :
    bipartiteMap
      (((4 : ℂ)⁻¹ • leftTransferMatrix erratumGate4 1) ^ 3)
      (((4 : ℂ)⁻¹ • rightTransferMatrix erratumGate4 1) ^ 3)
      ((bellPairState 4).submatrix (fun p : (Fin 1 → Fin 4) × (Fin 1 → Fin 4) ↦ (p.1 0, p.2 0))
        (fun p ↦ (p.1 0, p.2 0))) =
      (((4 : ℝ)⁻¹ • (1 : Matrix (Fin 1 → Fin 4) (Fin 1 → Fin 4) ℂ)) ⊗ₖ
        ((4 : ℝ)⁻¹ • (1 : Matrix (Fin 1 → Fin 4) (Fin 1 → Fin 4) ℂ))) := by
  have hP : IsCompleteProjSet erratumProj4 := by
    rw [erratumProj4_def]; exact isCompleteProjSet_rankTwoProj (m := 2) erratumUnit4
  rw [leftTransferMatrix_erratumGate4_one_pow_three, rightTransferMatrix_erratumGate4_one_pow_three,
    bipartiteMap_foldedDephase_eq_blockDephase hP hP 1]
  have hdeph_pair : dephasedPairState erratumProj4 erratumProj4 =
      ((4 : ℝ)⁻¹ • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ⊗ₖ
        ((4 : ℝ)⁻¹ • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    rw [dephasedPairState_def]
    have hcoeff : ∀ α β : Fin 2,
        (if (chargeDim erratumProj4 α : ℝ) = 0 ∨ (chargeDim erratumProj4 β : ℝ) = 0 then (0 : ℝ)
          else bellChargeJointProb erratumProj4 erratumProj4 α β /
            ((chargeDim erratumProj4 α : ℝ) * (chargeDim erratumProj4 β : ℝ))) =
        (16 : ℝ)⁻¹ := fun α β ↦ by
      rw [chargeDim_erratumProj4, chargeDim_erratumProj4, bellChargeJointProb_erratumProj4]
      norm_num
    ext ⟨a, b⟩ ⟨c, e⟩
    have hsumL : erratumProj4 0 a c + erratumProj4 1 a c = (1 : Matrix (Fin 4) (Fin 4) ℂ) a c := by
      simpa [Matrix.sum_apply, Fin.sum_univ_two] using congrFun (congrFun hP.sum_eq_one a) c
    have hsumR : erratumProj4 0 b e + erratumProj4 1 b e = (1 : Matrix (Fin 4) (Fin 4) ℂ) b e := by
      simpa [Matrix.sum_apply, Fin.sum_univ_two] using congrFun (congrFun hP.sum_eq_one b) e
    simp only [hcoeff, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, RCLike.real_smul_eq_coe_mul]
    have hfac : ((16 : ℝ)⁻¹ : ℂ) * (erratumProj4 0 a c * erratumProj4 0 b e) +
        ((16 : ℝ)⁻¹ : ℂ) * (erratumProj4 0 a c * erratumProj4 1 b e) +
        (((16 : ℝ)⁻¹ : ℂ) * (erratumProj4 1 a c * erratumProj4 0 b e) +
        ((16 : ℝ)⁻¹ : ℂ) * (erratumProj4 1 a c * erratumProj4 1 b e)) =
        ((16 : ℝ)⁻¹ : ℂ) *
          ((erratumProj4 0 a c + erratumProj4 1 a c) *
            (erratumProj4 0 b e + erratumProj4 1 b e)) := by ring
    push_cast at hfac ⊢
    rw [hfac, hsumL, hsumR]
    simp only [Matrix.one_apply]
    by_cases h1 : a = c <;> by_cases h2 : b = e <;> simp only [h1, h2, ↓reduceIte, mul_one,
      mul_zero] <;> norm_num
  have hblock := dephasedPairState_eq_blockDephase hP hP
  rw [hdeph_pair] at hblock
  let e1 : (Fin 1 → Fin 4) × (Fin 1 → Fin 4) ≃ Fin 4 × Fin 4 :=
    Equiv.prodCongr (Equiv.funUnique (Fin 1) (Fin 4)) (Equiv.funUnique (Fin 1) (Fin 4))
  let eIdx : ((Fin 1 → Fin 2) × (Fin 1 → Fin 2)) ≃ Fin 2 × Fin 2 :=
    Equiv.prodCongr (Equiv.funUnique (Fin 1) (Fin 2)) (Equiv.funUnique (Fin 1) (Fin 2))
  have hsub_bell :
      ((bellPairState 4).submatrix (fun p : (Fin 1 → Fin 4) × (Fin 1 → Fin 4) ↦ (p.1 0, p.2 0))
        (fun p ↦ (p.1 0, p.2 0))) =
      (bellPairState 4).submatrix e1 e1 := rfl
  have hproj_sub : ∀ ab : (Fin 1 → Fin 2) × (Fin 1 → Fin 2),
      ((Matrix.piKronecker fun i : Fin 1 ↦ erratumProj4 (ab.1 i)) ⊗ₖ
        (Matrix.piKronecker fun j : Fin 1 ↦ erratumProj4 (ab.2 j))) =
        (erratumProj4 (eIdx ab).1 ⊗ₖ erratumProj4 (eIdx ab).2).submatrix e1 e1 := fun ab ↦ by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp [e1, eIdx, Matrix.kroneckerMap_apply, Matrix.piKronecker_apply]
  rw [hsub_bell]
  have htr_sub : ∀ M : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ,
      (M.submatrix e1 e1).trace = M.trace := fun M ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact e1.sum_comp fun x ↦ M x x
  have hdeph_equiv :
      Matrix.blockDephase
        (fun ab : (Fin 1 → Fin 2) × (Fin 1 → Fin 2) ↦
          (Matrix.piKronecker fun i : Fin 1 ↦ erratumProj4 (ab.1 i)) ⊗ₖ
            (Matrix.piKronecker fun j : Fin 1 ↦ erratumProj4 (ab.2 j)))
        ((bellPairState 4).submatrix e1 e1) =
      (Matrix.blockDephase
        (fun ab : Fin 2 × Fin 2 ↦ erratumProj4 ab.1 ⊗ₖ erratumProj4 ab.2)
        (bellPairState 4)).submatrix e1 e1 := by
    ext p q
    simp only [Matrix.blockDephase_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply,
      hproj_sub, Matrix.submatrix_mul_equiv, htr_sub]
    exact eIdx.sum_comp fun ab : Fin 2 × Fin 2 ↦
      (if (erratumProj4 ab.1 ⊗ₖ erratumProj4 ab.2).trace = 0 then (0 : ℂ)
        else (erratumProj4 ab.1 ⊗ₖ erratumProj4 ab.2).trace⁻¹ *
          ((erratumProj4 ab.1 ⊗ₖ erratumProj4 ab.2) * bellPairState 4).trace) *
        (erratumProj4 ab.1 ⊗ₖ erratumProj4 ab.2) (e1 p) (e1 q)
  rw [hdeph_equiv, hblock]
  ext ⟨a, b⟩ ⟨c, e⟩
  have ha_eq : (a = c) ↔ (a 0 = c 0) :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  have hb_eq : (b = e) ↔ (b 0 = e 0) :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  simp [e1, Matrix.kroneckerMap_apply, Matrix.one_apply, ha_eq, hb_eq]

/-- Exact finite-distance entanglement entropy of `erratumGate4` at
`l = 1, x = 3, t = 2, L = 10`. -/
theorem entanglementEntropy_erratumGate4_counterexample :
    entanglementEntropy erratumGate4 10 1 3 2 = 8 * Real.log 2 := by
  have hC := isChargedDualUnitary_erratumGate4
  have hU := hC.isDualUnitary
  have hP := hC.projLeft
  obtain ⟨e₁, W, hW, hfac, _, _⟩ :=
    exists_intermediate_transfer_factorization (d := 4) (by omega) hU 10 1 3 2
      (by omega) (by omega) (by omega) (by omega)
  have hp : min 3 (2 * 2 - 1) = 3 := by omega
  have h4 : ((4 : ℕ) : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by norm_num
  rw [hp, h4, leftTransferMatrix_erratumGate4_one_pow_three,
    rightTransferMatrix_erratumGate4_one_pow_three] at hfac
  obtain ⟨e_k, hdeph⟩ := bipartiteMap_dephase_coreTwoIntervalState (by omega : 1 ≤ 4) hC
    (l := 1) (x := 3) (t := 2) (by omega) (by omega) (by omega)
  obtain ⟨e₂, htarget⟩ := submatrix_stripped_to_dephasedTarget erratumProj4 erratumProj4
    (Nat.sub_le _ _) e_k
    (bipartiteMap (Matrix.piKronecker fun _ : Fin 1 ↦ foldedDephase erratumProj4)
      (Matrix.piKronecker fun _ : Fin 1 ↦ foldedDephase erratumProj4)
      (coreTwoIntervalState erratumGate4 1 3 2))
    hdeph
  have hk : 1 - Int.natAbs ((2 * (2 : ℕ) : ℤ) - ((3 : ℕ) + (1 : ℕ) : ℤ)) = 1 := by decide
  have hfull : (W * reducedDensityMatrix erratumGate4 10 1 3 2 * Wᴴ).submatrix
      (e₁.trans e₂).symm (e₁.trans e₂).symm =
      (Matrix.piKronecker fun _ :
          Fin (4 * 1 - 2 * (1 - Int.natAbs ((2 * (2 : ℕ) : ℤ) - ((3 : ℕ) + (1 : ℕ) : ℤ)))) ↦
          (((4 : ℕ) : ℝ)⁻¹ • (1 : Matrix (Fin 4) (Fin 4) ℂ))) ⊗ₖ
        (Matrix.piKronecker fun _ :
          Fin (1 - Int.natAbs ((2 * (2 : ℕ) : ℤ) - ((3 : ℕ) + (1 : ℕ) : ℤ))) ↦
          dephasedPairState erratumProj4 erratumProj4) := by
    have hsub : (W * reducedDensityMatrix erratumGate4 10 1 3 2 * Wᴴ).submatrix
        (e₁.trans e₂).symm (e₁.trans e₂).symm =
        ((W * reducedDensityMatrix erratumGate4 10 1 3 2 * Wᴴ).submatrix e₁.symm e₁.symm).submatrix
          e₂.symm e₂.symm := by
      ext i j; simp
    rw [hsub, hfac, htarget]
  have hWW : Wᴴ * W = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
  have hent : entanglementEntropy erratumGate4 10 1 3 2 =
      ((W * reducedDensityMatrix erratumGate4 10 1 3 2 * Wᴴ).submatrix
        (e₁.trans e₂).symm (e₁.trans e₂).symm).vonNeumannEntropy := by
    rw [entanglementEntropy_def, Matrix.vonNeumannEntropy_submatrix_equiv,
      Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hWW]
  rw [hent, hfull,
    vonNeumannEntropy_dephasedTarget (d := 4) (by omega) hP hP (l := 1)
      (k := 1 - Int.natAbs ((2 * (2 : ℕ) : ℤ) - ((3 : ℕ) + (1 : ℕ) : ℤ))) (by omega),
    bellChargeMutualInfo_erratumProj4, hk]
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  norm_num [hlog4]; ring

/-- **Refutation of literal Eq. (32) / Theorem 2 for complex projectors**: with the paper's literal
untransposed formula `chargeMutualInfo` ($c_{\alpha,\beta} = \mathrm{tr}(\Pi^{\mathrm{L}}_\alpha
\Pi^{\mathrm{R}}_\beta) / d$), the upper bound fails strictly on `erratumGate4` at
`l = 1, x = 3, t = 2, L = 10` (`8 * log 2 > 7 * log 2`). -/
theorem not_theorem2_literal_chargeMutualInfo :
    ¬ (entanglementEntropy erratumGate4 10 1 3 2 ≤
        4 * (1 : ℝ) * Real.log 4 -
          ((1 - Int.natAbs ((2 * 2 : ℤ) - (3 + 1 : ℤ)) : ℕ) : ℝ) *
            chargeMutualInfo erratumProj4 erratumProj4) := by
  rw [entanglementEntropy_erratumGate4_counterexample, chargeMutualInfo_erratumProj4]
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hk : ((1 - Int.natAbs ((2 * 2 : ℤ) - (3 + 1 : ℤ)) : ℕ) : ℝ) = 1 := by norm_num
  rw [hlog4, hk]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end Papers.arxiv_2408_16750
