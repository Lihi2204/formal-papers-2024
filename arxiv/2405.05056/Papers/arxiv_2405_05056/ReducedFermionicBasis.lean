module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05056.MassiveDiracSpectra

/-!
# Reduced Real Fermion Subspace, Chirally-Graded Pairing, and Orthonormal Basis

This module formalizes the `J`-invariant real fermion subspace `F_N^{ℝ}`, the alternating
chirally-graded bilinear pairing `reducedFermionicForm`, its matrix representation
`reducedFermionicMatrix`, and the explicit canonical `H`-independent orthonormal `ℝ`-basis
`stdRealFermionBasis` of `F_N^{ℝ}` from Section 2.3 of Khalkhali, Pagliaroli, and Verhoeven,
*Large N limit of fuzzy geometries coupled to fermions* (`arXiv:2405.05056`). All results are
proved under standard Lean axioms.

## Source correspondence

* Section 2.3 (`subsec:fermionic_model`, lines 350–370): real fermion subspace `F_N^{ℝ}`,
  chirally-graded antisymmetric bilinear pairing `(ψ₁, ψ₂) ↦ Re ⟪J ψ₁, Γ D ψ₂⟫_ℂ`, and
  block decomposition into `N` `2 × 2` diagonal and `N(N - 1)/2` `4 × 4` off-diagonal sectors.
-/

public section
noncomputable section

open Complex
open scoped ComplexConjugate ContinuousLinearMap InnerProductSpace Matrix

namespace Papers.arxiv_2405_05056

section ReducedFermionicBasis

/-- Real `J`-invariant fermion subspace `F_N^{ℝ} = {ψ ∈ M_N(ℂ) ⊗ ℂ² | J ψ = ψ}` for
`J = matTensorConj N pauliRealConj`. -/
def realFermionSubspace (N : ℕ) :
    Submodule ℝ (Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2))) where
  carrier := {ψ | matTensorConj N pauliRealConj ψ = ψ}
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; rw [ha, hb]
  zero_mem' := by simp
  smul_mem' r ψ hψ := by
    change matTensorConj N pauliRealConj ((r : ℂ) • ψ) = (r : ℂ) • ψ
    rw [map_smulₛₗ, Complex.conj_ofReal, hψ]

/-- Membership characterization for `realFermionSubspace`. -/
@[simp] theorem mem_realFermionSubspace_iff (N : ℕ)
    (ψ : Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2))) :
    ψ ∈ realFermionSubspace N ↔ matTensorConj N pauliRealConj ψ = ψ := by rfl

private theorem matTensorConj_pauliRealConj_apply_apply (N : ℕ)
    (X : Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2))) :
    matTensorConj N pauliRealConj (matTensorConj N pauliRealConj X) = X := by
  ext i j; simp

private theorem inner_realFermionSubspace_symm {N : ℕ}
    {ψ₁ ψ₂ : Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2))}
    (h₁ : ψ₁ ∈ realFermionSubspace N) (h₂ : ψ₂ ∈ realFermionSubspace N) :
    ⟪ψ₁, ψ₂⟫_ℂ = ⟪ψ₂, ψ₁⟫_ℂ := by
  have h := inner_matTensorConj_pauliRealConj ψ₁ ψ₂
  rw [(mem_realFermionSubspace_iff N ψ₁).mp h₁, (mem_realFermionSubspace_iff N ψ₂).mp h₂] at h
  exact h

/-- Chirally-graded reduced real fermionic bilinear pairing `(ψ₁, ψ₂) ↦ Re ⟪J ψ₁, Γ D ψ₂⟫_ℂ` on
`realFermionSubspace N`, matching Section 2.3's reduced Pfaffian action (with chirality
`Γ = massiveGrading N` giving antisymmetry `Aᵀ = -A`, correcting the ungraded symmetric KO-0
pairing). -/
def reducedFermionicForm (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ} (_hH : H.IsHermitian) (m : ℝ)
    (ψ₁ ψ₂ : realFermionSubspace N) : ℝ :=
  (⟪matTensorConj N pauliRealConj ψ₁.1, massiveGrading N (massiveDiracOp N H m ψ₂.1)⟫_ℂ).re

/-- Evaluation formula for `reducedFermionicForm`. -/
@[simp] theorem reducedFermionicForm_apply (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ) (ψ₁ ψ₂ : realFermionSubspace N) :
    reducedFermionicForm N hH m ψ₁ ψ₂ =
      (⟪matTensorConj N pauliRealConj ψ₁.1,
        massiveGrading N (massiveDiracOp N H m ψ₂.1)⟫_ℂ).re := by rfl

/-- `reducedFermionicForm` is alternating: `reducedFermionicForm N hH m ψ₁ ψ₂ =
-reducedFermionicForm N hH m ψ₂ ψ₁` and vanishes on the diagonal. -/
theorem reducedFermionicForm_alternating (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ) (ψ₁ ψ₂ : realFermionSubspace N) :
    reducedFermionicForm N hH m ψ₁ ψ₂ = -reducedFermionicForm N hH m ψ₂ ψ₁ ∧
      reducedFermionicForm N hH m ψ₁ ψ₁ = 0 := by
  have hskew : ∀ a b : realFermionSubspace N,
      reducedFermionicForm N hH m a b = -reducedFermionicForm N hH m b a := fun a b ↦ by
    rw [reducedFermionicForm_apply, reducedFermionicForm_apply,
      (mem_realFermionSubspace_iff N a.1).mp a.2,
      (mem_realFermionSubspace_iff N b.1).mp b.2]
    have hDadj : ContinuousLinearMap.adjoint (massiveDiracOp N H m) = massiveDiracOp N H m :=
      (isSelfAdjoint_massiveDiracOp N hH m).adjoint_eq
    have hΓadj : ContinuousLinearMap.adjoint (massiveGrading N) = massiveGrading N :=
      (isSelfAdjoint_massiveGrading N).adjoint_eq
    have hanti := congrArg (· b.1) (massiveGrading_mul_massiveDiracOp N H m)
    change massiveGrading N (massiveDiracOp N H m b.1) =
      -(massiveDiracOp N H m (massiveGrading N b.1)) at hanti
    have h2 : ⟪b.1, massiveGrading N (massiveDiracOp N H m a.1)⟫_ℂ =
        ⟪massiveGrading N (massiveDiracOp N H m a.1), b.1⟫_ℂ := by
      have hΓJ : massiveGrading N (massiveDiracOp N H m a.1) ∈ realFermionSubspace N := by
        rw [mem_realFermionSubspace_iff, conj_massiveGrading, conj_massiveDiracOp N hH m,
          (mem_realFermionSubspace_iff N a.1).mp a.2]
      exact inner_realFermionSubspace_symm b.2 hΓJ
    rw [h2]
    calc (⟪a.1, massiveGrading N (massiveDiracOp N H m b.1)⟫_ℂ).re
        = -(⟪a.1, massiveDiracOp N H m (massiveGrading N b.1)⟫_ℂ).re := by
          rw [hanti, inner_neg_right, Complex.neg_re]
      _ = -(⟪massiveDiracOp N H m a.1, massiveGrading N b.1⟫_ℂ).re := by
          conv_lhs => rw [← hDadj, ContinuousLinearMap.adjoint_inner_right]
      _ = -(⟪massiveGrading N (massiveDiracOp N H m a.1), b.1⟫_ℂ).re := by
          conv_lhs => rw [← hΓadj, ContinuousLinearMap.adjoint_inner_right]
  exact ⟨hskew ψ₁ ψ₂, by linarith [hskew ψ₁ ψ₁]⟩

/-- Left additivity of `reducedFermionicForm`. -/
theorem reducedFermionicForm_add_left (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ) (ψ₁ ψ₁' ψ₂ : realFermionSubspace N) :
    reducedFermionicForm N hH m (ψ₁ + ψ₁') ψ₂ =
      reducedFermionicForm N hH m ψ₁ ψ₂ + reducedFermionicForm N hH m ψ₁' ψ₂ := by
  simp only [reducedFermionicForm_apply, Submodule.coe_add, map_add, inner_add_left,
    Complex.add_re]

/-- Left `ℝ`-homogeneity of `reducedFermionicForm`. -/
theorem reducedFermionicForm_smul_left (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ) (r : ℝ) (ψ₁ ψ₂ : realFermionSubspace N) :
    reducedFermionicForm N hH m (r • ψ₁) ψ₂ = r * reducedFermionicForm N hH m ψ₁ ψ₂ := by
  simp only [reducedFermionicForm_apply, SetLike.val_smul]
  change (⟪matTensorConj N pauliRealConj ((r : ℂ) • ψ₁.1), _⟫_ℂ).re = _
  rw [map_smulₛₗ, Complex.conj_ofReal, inner_smul_left, Complex.conj_ofReal,
    Complex.re_ofReal_mul]

/-- Right additivity of `reducedFermionicForm`. -/
theorem reducedFermionicForm_add_right (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ) (ψ₁ ψ₂ ψ₂' : realFermionSubspace N) :
    reducedFermionicForm N hH m ψ₁ (ψ₂ + ψ₂') =
      reducedFermionicForm N hH m ψ₁ ψ₂ + reducedFermionicForm N hH m ψ₁ ψ₂' := by
  simp only [reducedFermionicForm_apply, Submodule.coe_add, map_add, inner_add_right,
    Complex.add_re]

/-- Right `ℝ`-homogeneity of `reducedFermionicForm`. -/
theorem reducedFermionicForm_smul_right (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ) (r : ℝ) (ψ₁ ψ₂ : realFermionSubspace N) :
    reducedFermionicForm N hH m ψ₁ (r • ψ₂) = r * reducedFermionicForm N hH m ψ₁ ψ₂ := by
  simp only [reducedFermionicForm_apply, SetLike.val_smul]
  change (⟪_, massiveGrading N (massiveDiracOp N H m ((r : ℂ) • ψ₂.1))⟫_ℂ).re = _
  rw [map_smul, map_smul, inner_smul_right, Complex.re_ofReal_mul]

/-- Pairwise coordinate representation matrix of `reducedFermionicForm N hH m` in an ordered
`ℝ`-basis `b` of `realFermionSubspace N`. -/
def reducedFermionicMatrix {n : ℕ} (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (m : ℝ) (b : Module.Basis (Fin n) ℝ (realFermionSubspace N)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ reducedFermionicForm N hH m (b i) (b j)

/-- Definitional expansion of `reducedFermionicMatrix`. -/
theorem reducedFermionicMatrix_def {n : ℕ} (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ) (b : Module.Basis (Fin n) ℝ (realFermionSubspace N)) :
    reducedFermionicMatrix N hH m b =
      Matrix.of fun i j ↦ reducedFermionicForm N hH m (b i) (b j) := by rfl

/-- Entrywise evaluation of `reducedFermionicMatrix`. -/
@[simp] theorem reducedFermionicMatrix_apply {n : ℕ} (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ) (b : Module.Basis (Fin n) ℝ (realFermionSubspace N))
    (i j : Fin n) :
    reducedFermionicMatrix N hH m b i j = reducedFermionicForm N hH m (b i) (b j) := by rfl

/-- `reducedFermionicMatrix` is an alternating matrix over `ℝ`. -/
theorem isAlternating_reducedFermionicMatrix {n : ℕ} (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ) (b : Module.Basis (Fin n) ℝ (realFermionSubspace N)) :
    (reducedFermionicMatrix N hH m b).IsAlternating := by
  rw [Matrix.isAlternating_iff]
  exact ⟨by ext i j; exact (reducedFermionicForm_alternating N hH m (b j) (b i)).1,
    fun i ↦ (reducedFermionicForm_alternating N hH m (b i) (b i)).2⟩

/-- Explicit `ℝ`-linear projection `P_J(X) = (X + J X) / 2` onto `realFermionSubspace N`. -/
private def realSymmetrizer (N : ℕ)
    (X : Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2))) : realFermionSubspace N :=
  ⟨(1 / 2 : ℝ) • (X + matTensorConj N pauliRealConj X), by
    rw [mem_realFermionSubspace_iff]
    change matTensorConj N pauliRealConj (((1 / 2 : ℝ) : ℂ) • _) = ((1 / 2 : ℝ) : ℂ) • _
    rw [map_smulₛₗ, Complex.conj_ofReal, map_add, matTensorConj_pauliRealConj_apply_apply N X,
      add_comm]⟩

/-- Real-pair spinor `e_0^+ = ![1, 0]` (`pauliRealConj`-even). -/
def realSpinorE0Plus : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
/-- Real-pair spinor `e_0^- = ![0, I]` (`pauliRealConj`-even). -/
def realSpinorE0Minus : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, Complex.I]
/-- Real-pair spinor `e_1^+ = ![I, 0]` (`pauliRealConj`-odd). -/
def realSpinorE1Plus : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![Complex.I, 0]
/-- Real-pair spinor `e_1^- = ![0, 1]` (`pauliRealConj`-odd). -/
def realSpinorE1Minus : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]

private theorem pauliRealConj_realSpinors :
    pauliRealConj realSpinorE0Plus = realSpinorE0Plus ∧
      pauliRealConj realSpinorE0Minus = realSpinorE0Minus ∧
      pauliRealConj realSpinorE1Plus = -realSpinorE1Plus ∧
      pauliRealConj realSpinorE1Minus = -realSpinorE1Minus := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · ext i; fin_cases i <;>
    simp [pauliRealConj_apply, realSpinorE0Plus, realSpinorE0Minus, realSpinorE1Plus,
      realSpinorE1Minus]

private theorem inner_realSpinors :
    ⟪realSpinorE0Plus, realSpinorE0Plus⟫_ℂ = 1 ∧
      ⟪realSpinorE0Minus, realSpinorE0Minus⟫_ℂ = 1 ∧
      ⟪realSpinorE0Plus, realSpinorE0Minus⟫_ℂ = 0 ∧
      ⟪realSpinorE0Minus, realSpinorE0Plus⟫_ℂ = 0 ∧
      ⟪realSpinorE1Plus, realSpinorE1Plus⟫_ℂ = 1 ∧
      ⟪realSpinorE1Minus, realSpinorE1Minus⟫_ℂ = 1 ∧
      ⟪realSpinorE1Plus, realSpinorE1Minus⟫_ℂ = 0 ∧
      ⟪realSpinorE1Minus, realSpinorE1Plus⟫_ℂ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [-_root_.inner_self_eq_norm_sq_to_K, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, realSpinorE0Plus, realSpinorE0Minus, realSpinorE1Plus, realSpinorE1Minus]

/-- Action of `σ₃ σ₁` on the real-pair spinors `e_0^±, e_1^±`. -/
theorem pauliSigma31_realSpinors :
    pauliSigma3CLM (pauliSigma1CLM realSpinorE0Plus) = -realSpinorE1Minus ∧
      pauliSigma3CLM (pauliSigma1CLM realSpinorE0Minus) = realSpinorE1Plus ∧
      pauliSigma3CLM (pauliSigma1CLM realSpinorE1Plus) = -realSpinorE0Minus ∧
      pauliSigma3CLM (pauliSigma1CLM realSpinorE1Minus) = realSpinorE0Plus := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    ext i; rw [pauliSigma3CLM_def, pauliSigma1CLM_def]
    change (toE2CLM pauliSigma3 (toE2CLM pauliSigma1 _)).ofLp i = _; rw [toE2CLM_apply_coord]
    fin_cases i <;> simp [pauliSigma1_eq, pauliSigma3_eq, realSpinorE0Plus, realSpinorE0Minus,
      realSpinorE1Plus, realSpinorE1Minus])

/-- Action of `σ₃ σ₂` on the real-pair spinors `e_0^±, e_1^±`. -/
theorem pauliSigma32_realSpinors :
    pauliSigma3CLM (pauliSigma2CLM realSpinorE0Plus) = -realSpinorE0Minus ∧
      pauliSigma3CLM (pauliSigma2CLM realSpinorE0Minus) = realSpinorE0Plus ∧
      pauliSigma3CLM (pauliSigma2CLM realSpinorE1Plus) = realSpinorE1Minus ∧
      pauliSigma3CLM (pauliSigma2CLM realSpinorE1Minus) = -realSpinorE1Plus := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    ext i; rw [pauliSigma3CLM_def, pauliSigma2CLM_def]
    change (toE2CLM pauliSigma3 (toE2CLM pauliSigma2 _)).ofLp i = _; rw [toE2CLM_apply_coord]
    fin_cases i <;> simp [pauliSigma2_eq, pauliSigma3_eq, realSpinorE0Plus, realSpinorE0Minus,
      realSpinorE1Plus, realSpinorE1Minus])

private theorem inner_single_single {N : ℕ} (a b c d : Fin N) :
    ⟪Matrix.single a b (1 : ℂ), Matrix.single c d (1 : ℂ)⟫_ℂ =
      if a = c ∧ b = d then 1 else 0 := by
  simp only [frobenius_inner_apply, Matrix.single_apply]
  by_cases h : a = c ∧ b = d
  · rcases h with ⟨rfl, rfl⟩
    rw [ite_eq_left_iff.mpr fun h' ↦ absurd ⟨rfl, rfl⟩ h',
      Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
        simp [hi.symm]) (fun ha ↦ absurd (Finset.mem_univ a) ha),
      Finset.sum_eq_single b (fun j _ hj ↦ by simp [hj.symm])
        (fun hb ↦ absurd (Finset.mem_univ b) hb)]
    simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases ha : a = i ∧ b = j
    · rcases ha with ⟨rfl, rfl⟩
      have hc : ¬(c = a ∧ d = b) := fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
      simp [hc]
    · simp [ha]

private theorem inner_stdBasis_stdBasis {N : ℕ} (p q : Fin N × Fin N) :
    ⟪Matrix.stdBasis ℂ (Fin N) (Fin N) p, Matrix.stdBasis ℂ (Fin N) (Fin N) q⟫_ℂ =
      if p = q then 1 else 0 := by
  rw [Matrix.stdBasis_eq_single, Matrix.stdBasis_eq_single, inner_single_single]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hne : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun ⟨h1, h2⟩ ↦ hpq (Prod.ext h1 h2)
    simp [hpq, hne]

/-- Explicit `2`-dimensional real diagonal basis vector on `(i, s)` (`s : Fin 2`) inside
`realFermionSubspace N`: `E_{ii} ⊗ e_0^+` and `E_{ii} ⊗ e_0^-`. -/
def diagRealSpinor (N : ℕ) (i : Fin N) (s : Fin 2) : realFermionSubspace N :=
  ⟨matTensor (Matrix.stdBasis ℂ (Fin N) (Fin N) (i, i))
      (if s = 0 then realSpinorE0Plus else realSpinorE0Minus), by
    rw [mem_realFermionSubspace_iff, matTensorConj_matTensor, Matrix.stdBasis_eq_single,
      show (Matrix.single i i (1 : ℂ))ᴴ = Matrix.single i i (1 : ℂ) by
        ext r c; simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]]
    split_ifs <;> simp [pauliRealConj_realSpinors.1, pauliRealConj_realSpinors.2.1]⟩

/-- Underlying tensor value of `diagRealSpinor`. -/
theorem diagRealSpinor_coe (N : ℕ) (i : Fin N) (s : Fin 2) :
    (diagRealSpinor N i s).1 = matTensor (Matrix.stdBasis ℂ (Fin N) (Fin N) (i, i))
      (if s = 0 then realSpinorE0Plus else realSpinorE0Minus) := by rfl

private theorem reducedFermionicForm_diagReal_diag (N : ℕ) (lam : Fin N → ℝ) (m : ℝ)
    (i j : Fin N) (s t : Fin 2) :
    reducedFermionicForm N (ProbabilityTheory.isHermitian_diagReal lam) m
        (diagRealSpinor N i s) (diagRealSpinor N j t) =
      if i = j then (if s = 0 ∧ t = 1 then m else if s = 1 ∧ t = 0 then -m else 0) else 0 := by
  rw [reducedFermionicForm_apply, (mem_realFermionSubspace_iff N _).mp (diagRealSpinor N i s).2,
    diagRealSpinor_coe, diagRealSpinor_coe, massiveDiracOp_matTensor,
    fuzzyDiracOp_diagReal_stdBasis, sub_self, Complex.ofReal_zero, zero_smul, matTensor_zero_left,
    zero_add, map_smul, massiveGrading_matTensor, ← matTensor_smul_right, inner_matTensor,
    inner_stdBasis_stdBasis]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, one_mul]
    fin_cases s <;> fin_cases t <;>
      simp only [Fin.isValue, Fin.reduceFinMk, ↓reduceIte, zero_ne_one, one_ne_zero,
        and_self, and_true, and_false,
        pauliSigma32_realSpinors.1, pauliSigma32_realSpinors.2.1,
        inner_smul_right, inner_neg_right,
        inner_realSpinors.1, inner_realSpinors.2.1,
        inner_realSpinors.2.2.1, inner_realSpinors.2.2.2.1,
        mul_zero, mul_one, mul_neg, neg_zero, Complex.zero_re, Complex.neg_re, Complex.ofReal_re]
  · have hneq : (i, i) ≠ (j, j) := fun h ↦ hij (congrArg Prod.fst h)
    simp [hneq, hij]

/-- Index set of strictly upper-triangular matrix pairs `i < j`. -/
abbrev UpperPair (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}

/-- Normalized symmetric off-diagonal matrix unit `(1 / √2) (E_{ij} + E_{ji})`. -/
def symMatUnit (N : ℕ) (p : UpperPair N) : Matrix (Fin N) (Fin N) ℂ :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (Matrix.single p.1.1 p.1.2 1 + Matrix.single p.1.2 p.1.1 1)

/-- Normalized skew-symmetric off-diagonal matrix unit `(1 / √2) (E_{ij} - E_{ji})`. -/
def skewMatUnit (N : ℕ) (p : UpperPair N) : Matrix (Fin N) (Fin N) ℂ :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (Matrix.single p.1.1 p.1.2 1 - Matrix.single p.1.2 p.1.1 1)

private theorem symMatUnit_conjTranspose {N : ℕ} (p : UpperPair N) :
    (symMatUnit N p)ᴴ = symMatUnit N p := by
  ext r c
  simp only [symMatUnit, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul, star_mul', RCLike.star_def, map_add, map_inv₀,
    Complex.conj_ofReal]
  by_cases h1 : p.1.1 = c ∧ p.1.2 = r <;> by_cases h2 : p.1.2 = c ∧ p.1.1 = r
  · exact absurd (h1.1.trans h2.1.symm) (ne_of_lt p.2)
  · rcases h1 with ⟨rfl, rfl⟩; simp [(ne_of_lt p.2).symm]
  · rcases h2 with ⟨rfl, rfl⟩; simp [(ne_of_lt p.2).symm]
  · have h1' : ¬(p.1.1 = r ∧ p.1.2 = c) := fun ⟨a, b⟩ ↦ h2 ⟨b, a⟩
    have h2' : ¬(p.1.2 = r ∧ p.1.1 = c) := fun ⟨a, b⟩ ↦ h1 ⟨b, a⟩
    simp [h1, h2, h1', h2']

private theorem skewMatUnit_conjTranspose {N : ℕ} (p : UpperPair N) :
    (skewMatUnit N p)ᴴ = -skewMatUnit N p := by
  ext r c
  simp only [skewMatUnit, Matrix.neg_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.single_apply, smul_eq_mul, star_mul', RCLike.star_def, map_sub,
    map_inv₀, Complex.conj_ofReal]
  by_cases h1 : p.1.1 = c ∧ p.1.2 = r <;> by_cases h2 : p.1.2 = c ∧ p.1.1 = r
  · exact absurd (h1.1.trans h2.1.symm) (ne_of_lt p.2)
  · rcases h1 with ⟨rfl, rfl⟩; simp [ne_of_lt p.2, (ne_of_lt p.2).symm]
  · rcases h2 with ⟨rfl, rfl⟩; simp [ne_of_lt p.2, (ne_of_lt p.2).symm]
  · have h1' : ¬(p.1.1 = r ∧ p.1.2 = c) := fun ⟨a, b⟩ ↦ h2 ⟨b, a⟩
    have h2' : ¬(p.1.2 = r ∧ p.1.1 = c) := fun ⟨a, b⟩ ↦ h1 ⟨b, a⟩
    simp [h1, h2, h1', h2']

private theorem sqrt2_inv_sq_mul_two :
    (((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ)) * 2 = 1 := by
  have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [← sq, inv_pow, hsq]; norm_num

private theorem inner_diag_symMatUnit {N : ℕ} (i : Fin N) (p : UpperPair N) :
    ⟪Matrix.stdBasis ℂ (Fin N) (Fin N) (i, i), symMatUnit N p⟫_ℂ = 0 := by
  rw [Matrix.stdBasis_eq_single, symMatUnit, inner_smul_right, inner_add_right,
    inner_single_single, inner_single_single]
  have h1 : ¬(i = p.1.1 ∧ i = p.1.2) := fun ⟨ha, hb⟩ ↦ ne_of_lt p.2 (ha.symm.trans hb)
  have h2 : ¬(i = p.1.2 ∧ i = p.1.1) := fun ⟨ha, hb⟩ ↦ ne_of_lt p.2 (hb.symm.trans ha)
  simp [h1, h2]

private theorem inner_diag_skewMatUnit {N : ℕ} (i : Fin N) (p : UpperPair N) :
    ⟪Matrix.stdBasis ℂ (Fin N) (Fin N) (i, i), skewMatUnit N p⟫_ℂ = 0 := by
  rw [Matrix.stdBasis_eq_single, skewMatUnit, inner_smul_right, inner_sub_right,
    inner_single_single, inner_single_single]
  have h1 : ¬(i = p.1.1 ∧ i = p.1.2) := fun ⟨ha, hb⟩ ↦ ne_of_lt p.2 (ha.symm.trans hb)
  have h2 : ¬(i = p.1.2 ∧ i = p.1.1) := fun ⟨ha, hb⟩ ↦ ne_of_lt p.2 (hb.symm.trans ha)
  simp [h1, h2]

private theorem upperPair_offDiag_ne {N : ℕ} {p q : UpperPair N} (hpq : p ≠ q) :
    ¬(p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) ∧ ¬(p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) ∧
      ¬(p.1.2 = q.1.1 ∧ p.1.1 = q.1.2) ∧ ¬(p.1.2 = q.1.2 ∧ p.1.1 = q.1.1) :=
  ⟨fun ⟨h1, h2⟩ ↦ hpq (Subtype.ext (Prod.ext h1 h2)),
   fun ⟨h1, h2⟩ ↦ lt_asymm p.2 (h1 ▸ h2 ▸ q.2),
   fun ⟨h1, h2⟩ ↦ lt_asymm p.2 (h1 ▸ h2 ▸ q.2),
   fun ⟨h1, h2⟩ ↦ hpq (Subtype.ext (Prod.ext h2 h1))⟩

private theorem inner_symMatUnit_symMatUnit {N : ℕ} (p q : UpperPair N) :
    ⟪symMatUnit N p, symMatUnit N q⟫_ℂ = if p = q then 1 else 0 := by
  simp only [symMatUnit, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
    inner_add_left, inner_add_right, inner_single_single]
  by_cases hpq : p = q
  · subst hpq
    have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    simp only [↓reduceIte, and_self, hne, hne.symm, add_zero, zero_add, mul_one]
    rw [← two_mul, mul_comm 2, ← mul_assoc, sqrt2_inv_sq_mul_two]
  · obtain ⟨h11, h12, h21, h22⟩ := upperPair_offDiag_ne hpq
    simp [hpq, h11, h12, h21, h22]

private theorem inner_skewMatUnit_skewMatUnit {N : ℕ} (p q : UpperPair N) :
    ⟪skewMatUnit N p, skewMatUnit N q⟫_ℂ = if p = q then 1 else 0 := by
  simp only [skewMatUnit, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
    inner_sub_left, inner_sub_right, inner_single_single]
  by_cases hpq : p = q
  · subst hpq
    have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    simp only [↓reduceIte, and_self, hne, hne.symm, sub_zero, zero_sub, mul_one, mul_neg,
      sub_neg_eq_add]
    rw [← two_mul, mul_comm 2, ← mul_assoc, sqrt2_inv_sq_mul_two]
  · obtain ⟨h11, h12, h21, h22⟩ := upperPair_offDiag_ne hpq
    simp [hpq, h11, h12, h21, h22]

private theorem inner_symMatUnit_skewMatUnit {N : ℕ} (p q : UpperPair N) :
    ⟪symMatUnit N p, skewMatUnit N q⟫_ℂ = 0 := by
  simp only [symMatUnit, skewMatUnit, inner_smul_left, inner_smul_right, map_inv₀,
    Complex.conj_ofReal, inner_add_left, inner_sub_right, inner_single_single]
  by_cases hpq : p = q
  · subst hpq; simp [ne_of_lt p.2, (ne_of_lt p.2).symm]
  · obtain ⟨h11, h12, h21, h22⟩ := upperPair_offDiag_ne hpq
    simp [h11, h12, h21, h22]

/-- Action of `fuzzyDiracOp (diagReal lam)` on `symMatUnit N p`. -/
theorem fuzzyDiracOp_diagReal_symMatUnit {N : ℕ} (lam : Fin N → ℝ) (p : UpperPair N) :
    fuzzyDiracOp (ProbabilityTheory.diagReal lam) (symMatUnit N p) =
      ((lam p.1.1 - lam p.1.2 : ℝ) : ℂ) • skewMatUnit N p := by
  ext r c
  simp only [fuzzyDiracOp_diagReal_apply, symMatUnit, skewMatUnit, Matrix.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
  by_cases h1 : p.1.1 = r ∧ p.1.2 = c <;> by_cases h2 : p.1.2 = r ∧ p.1.1 = c
  · exact absurd (h1.1.trans h2.1.symm) (ne_of_lt p.2)
  · rcases h1 with ⟨rfl, rfl⟩; simp [h2]
  · rcases h2 with ⟨rfl, rfl⟩; simp [h1]; ring
  · simp [h1, h2]

/-- Action of `fuzzyDiracOp (diagReal lam)` on `skewMatUnit N p`. -/
theorem fuzzyDiracOp_diagReal_skewMatUnit {N : ℕ} (lam : Fin N → ℝ) (p : UpperPair N) :
    fuzzyDiracOp (ProbabilityTheory.diagReal lam) (skewMatUnit N p) =
      ((lam p.1.1 - lam p.1.2 : ℝ) : ℂ) • symMatUnit N p := by
  ext r c
  simp only [fuzzyDiracOp_diagReal_apply, symMatUnit, skewMatUnit, Matrix.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
  by_cases h1 : p.1.1 = r ∧ p.1.2 = c <;> by_cases h2 : p.1.2 = r ∧ p.1.1 = c
  · exact absurd (h1.1.trans h2.1.symm) (ne_of_lt p.2)
  · rcases h1 with ⟨rfl, rfl⟩; simp [h2]
  · rcases h2 with ⟨rfl, rfl⟩; simp [h1]; ring
  · simp [h1, h2]

/-- Four-dimensional real off-diagonal basis vector on `(p, t)` (`p : UpperPair N`, `t : Fin 4`)
inside `realFermionSubspace N`. -/
def offDiagRealSpinor (N : ℕ) (p : UpperPair N) (t : Fin 4) : realFermionSubspace N :=
  ⟨match t with
    | 0 => matTensor (symMatUnit N p) realSpinorE0Plus
    | 1 => matTensor (symMatUnit N p) realSpinorE0Minus
    | 2 => matTensor (skewMatUnit N p) realSpinorE1Plus
    | 3 => matTensor (skewMatUnit N p) realSpinorE1Minus, by
    have hneg : ∀ (A : Matrix (Fin N) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin 2)),
        matTensor (-A) (-v) = matTensor A v := fun A v ↦ by ext r c; simp
    fin_cases t <;>
      simp [mem_realFermionSubspace_iff, symMatUnit_conjTranspose, skewMatUnit_conjTranspose,
        pauliRealConj_realSpinors.1, pauliRealConj_realSpinors.2.1,
        pauliRealConj_realSpinors.2.2.1, pauliRealConj_realSpinors.2.2.2, hneg]⟩

/-- Underlying matrix-spinor value of `offDiagRealSpinor N p 0`. -/
theorem offDiagRealSpinor_coe_zero (N : ℕ) (p : UpperPair N) :
    (offDiagRealSpinor N p 0).1 = matTensor (symMatUnit N p) realSpinorE0Plus := by rfl
/-- Underlying matrix-spinor value of `offDiagRealSpinor N p 1`. -/
theorem offDiagRealSpinor_coe_one (N : ℕ) (p : UpperPair N) :
    (offDiagRealSpinor N p 1).1 = matTensor (symMatUnit N p) realSpinorE0Minus := by rfl
/-- Underlying matrix-spinor value of `offDiagRealSpinor N p 2`. -/
theorem offDiagRealSpinor_coe_two (N : ℕ) (p : UpperPair N) :
    (offDiagRealSpinor N p 2).1 = matTensor (skewMatUnit N p) realSpinorE1Plus := by rfl
/-- Underlying matrix-spinor value of `offDiagRealSpinor N p 3`. -/
theorem offDiagRealSpinor_coe_three (N : ℕ) (p : UpperPair N) :
    (offDiagRealSpinor N p 3).1 = matTensor (skewMatUnit N p) realSpinorE1Minus := by rfl

/-- Sum index set `(Fin N × Fin 2) ⊕ (UpperPair N × Fin 4)` of `2 N^2` real fermion modes. -/
abbrev RealPairIdx (N : ℕ) := (Fin N × Fin 2) ⊕ (UpperPair N × Fin 4)

/-- Indexed family of `2 N^2` orthonormal vectors in `realFermionSubspace N`. -/
def stdRealVec (N : ℕ) : RealPairIdx N → realFermionSubspace N
  | .inl (i, s) => diagRealSpinor N i s
  | .inr (p, t) => offDiagRealSpinor N p t

/-- Evaluation of `stdRealVec` on a diagonal index `.inl (i, s)`. -/
@[simp] theorem stdRealVec_inl (N : ℕ) (i : Fin N) (s : Fin 2) :
    stdRealVec N (.inl (i, s)) = diagRealSpinor N i s := by rfl

/-- Evaluation of `stdRealVec` on an off-diagonal index `.inr (p, t)`. -/
@[simp] theorem stdRealVec_inr (N : ℕ) (p : UpperPair N) (t : Fin 4) :
    stdRealVec N (.inr (p, t)) = offDiagRealSpinor N p t := by rfl

private theorem inner_stdRealVec {N : ℕ} (q₁ q₂ : RealPairIdx N) :
    ⟪(stdRealVec N q₁).1, (stdRealVec N q₂).1⟫_ℂ = if q₁ = q₂ then 1 else 0 := by
  have hSymSkew : ∀ (p q : UpperPair N),
      ⟪skewMatUnit N p, symMatUnit N q⟫_ℂ = 0 := fun p q ↦ by
    rw [← inner_conj_symm, inner_symMatUnit_skewMatUnit, map_zero]
  rcases q₁ with ⟨i, s⟩ | ⟨p, t⟩ <;> rcases q₂ with ⟨j, u⟩ | ⟨q, v⟩
  · rw [stdRealVec_inl, stdRealVec_inl, diagRealSpinor_coe, diagRealSpinor_coe,
      inner_matTensor, inner_stdBasis_stdBasis]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, one_mul]
      fin_cases s <;> fin_cases u <;>
        simp only [Fin.isValue, Fin.reduceFinMk, Sum.inl.injEq, Prod.mk.injEq, true_and,
          zero_ne_one, one_ne_zero, ↓reduceIte, inner_realSpinors.1, inner_realSpinors.2.1,
          inner_realSpinors.2.2.1, inner_realSpinors.2.2.2.1]
    · have hpq : (i, i) ≠ (j, j) := fun h ↦ hij (congrArg Prod.fst h)
      have hne : (Sum.inl (i, s) : RealPairIdx N) ≠ Sum.inl (j, u) :=
        fun h ↦ hij (congrArg Prod.fst (Sum.inl.inj h))
      simp [hpq, hne]
  · rw [stdRealVec_inl, stdRealVec_inr, diagRealSpinor_coe,
      ite_eq_right_iff.mpr fun h ↦ absurd h Sum.inl_ne_inr]
    fin_cases v <;> simp only [Fin.isValue, Fin.reduceFinMk, offDiagRealSpinor_coe_zero,
      offDiagRealSpinor_coe_one, offDiagRealSpinor_coe_two, offDiagRealSpinor_coe_three,
      inner_matTensor, inner_diag_symMatUnit, inner_diag_skewMatUnit, zero_mul]
  · rw [stdRealVec_inr, stdRealVec_inl, diagRealSpinor_coe,
      ite_eq_right_iff.mpr fun h ↦ absurd h Sum.inr_ne_inl]
    have h1 : ⟪symMatUnit N p, Matrix.stdBasis ℂ (Fin N) (Fin N) (j, j)⟫_ℂ = 0 := by
      rw [← inner_conj_symm, inner_diag_symMatUnit, map_zero]
    have h2 : ⟪skewMatUnit N p, Matrix.stdBasis ℂ (Fin N) (Fin N) (j, j)⟫_ℂ = 0 := by
      rw [← inner_conj_symm, inner_diag_skewMatUnit, map_zero]
    fin_cases t <;> simp only [Fin.isValue, Fin.reduceFinMk, offDiagRealSpinor_coe_zero,
      offDiagRealSpinor_coe_one, offDiagRealSpinor_coe_two, offDiagRealSpinor_coe_three,
      inner_matTensor, h1, h2, zero_mul]
  · rw [stdRealVec_inr, stdRealVec_inr]
    fin_cases t <;> fin_cases v <;>
      simp only [Fin.isValue, Fin.reduceFinMk,
        offDiagRealSpinor_coe_zero, offDiagRealSpinor_coe_one,
        offDiagRealSpinor_coe_two, offDiagRealSpinor_coe_three,
        inner_matTensor, inner_symMatUnit_symMatUnit,
        inner_skewMatUnit_skewMatUnit, inner_symMatUnit_skewMatUnit, hSymSkew, zero_mul,
        inner_realSpinors.1, inner_realSpinors.2.1, inner_realSpinors.2.2.1,
        inner_realSpinors.2.2.2.1, inner_realSpinors.2.2.2.2.1, inner_realSpinors.2.2.2.2.2.1,
        inner_realSpinors.2.2.2.2.2.2.1, inner_realSpinors.2.2.2.2.2.2.2,
        mul_zero, mul_one] <;>
      by_cases hpq : p = q <;> simp [hpq]

/-- Real-part orthonormality `Re ⟪stdRealVec N q₁, stdRealVec N q₂⟫_ℂ = δ_{q₁, q₂}`. -/
theorem real_inner_stdRealVec {N : ℕ} (q₁ q₂ : RealPairIdx N) :
    (⟪(stdRealVec N q₁).1, (stdRealVec N q₂).1⟫_ℂ).re = if q₁ = q₂ then 1 else 0 := by
  rw [inner_stdRealVec]; split_ifs <;> simp

private theorem eq_sum_stdRealVec {N : ℕ} (ψ : realFermionSubspace N) :
    ψ = ∑ q : RealPairIdx N, (⟪(stdRealVec N q).1, ψ.1⟫_ℂ).re • stdRealVec N q := by
  let S : realFermionSubspace N :=
    ∑ q : RealPairIdx N, (⟪(stdRealVec N q).1, ψ.1⟫_ℂ).re • stdRealVec N q
  have hJ : ∀ r c : Fin N, ψ.1 c r = pauliRealConj (ψ.1 r c) := fun r c ↦ by
    have h := congrArg (fun X : Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)) ↦ X c r)
      ((mem_realFermionSubspace_iff N ψ.1).mp ψ.2)
    simpa [matTensorConj_apply] using h.symm
  have hle : ∀ r c : Fin N, r ≤ c → S.1 r c = ψ.1 r c := fun r c hrc ↦ by
    have hS_eval : S.1 r c =
        (∑ i : Fin N, ∑ s : Fin 2,
          (((⟪(diagRealSpinor N i s).1, ψ.1⟫_ℂ).re : ℂ) • (diagRealSpinor N i s).1 r c)) +
        (∑ p : UpperPair N, ∑ t : Fin 4,
          (((⟪(offDiagRealSpinor N p t).1, ψ.1⟫_ℂ).re : ℂ) •
            (offDiagRealSpinor N p t).1 r c)) := by
      dsimp [S]; rw [Submodule.coe_sum]
      simp only [SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply,
        Fintype.sum_sum_type, Fintype.sum_prod_type]
      rfl
    rcases eq_or_lt_of_le hrc with rfl | hlt
    · have hoff0 : ∀ p : UpperPair N, ∀ t : Fin 4,
          (offDiagRealSpinor N p t).1 r r = 0 := fun p t ↦ by
        have h1' : ¬(p.1.1 = r ∧ p.1.2 = r) := fun ⟨a, b⟩ ↦ ne_of_lt p.2 (a.trans b.symm)
        have h2' : ¬(p.1.2 = r ∧ p.1.1 = r) := fun ⟨a, b⟩ ↦ ne_of_lt p.2 (b.trans a.symm)
        fin_cases t <;> simp [offDiagRealSpinor, symMatUnit, skewMatUnit, h1', h2']
      have hdiag_sum :
          (∑ i : Fin N, ∑ s : Fin 2,
            (((⟪(diagRealSpinor N i s).1, ψ.1⟫_ℂ).re : ℂ) • (diagRealSpinor N i s).1 r r)) =
          (((⟪(diagRealSpinor N r 0).1, ψ.1⟫_ℂ).re : ℂ) • realSpinorE0Plus +
            ((⟪(diagRealSpinor N r 1).1, ψ.1⟫_ℂ).re : ℂ) • realSpinorE0Minus) := by
        rw [Finset.sum_eq_single r (fun i _ hi ↦ Finset.sum_eq_zero fun s _ ↦ by
              fin_cases s <;> simp [diagRealSpinor, Matrix.stdBasis_eq_single, hi])
            (fun hr ↦ absurd (Finset.mem_univ r) hr), Fin.sum_univ_two]
        simp [diagRealSpinor, Matrix.stdBasis_eq_single]
      have hrr_inner : ∀ v : EuclideanSpace ℂ (Fin 2),
          ⟪matTensor (Matrix.stdBasis ℂ (Fin N) (Fin N) (r, r)) v, ψ.1⟫_ℂ = ⟪v, ψ.1 r r⟫_ℂ :=
        fun v ↦ by
          simp only [frobenius_inner_apply, matTensor_apply, Matrix.stdBasis_eq_single,
            Matrix.single_apply]
          rw [Finset.sum_eq_single r (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
              simp [hi.symm]) (fun hr ↦ absurd (Finset.mem_univ r) hr), Finset.sum_eq_single r
            (fun j _ hj ↦ by simp [hj.symm]) (fun hr ↦ absurd (Finset.mem_univ r) hr)]
          simp
      have hc0 : (⟪(diagRealSpinor N r 0).1, ψ.1⟫_ℂ).re = ((ψ.1 r r).ofLp 0).re := by
        rw [diagRealSpinor_coe]; simp only [↓reduceIte]; rw [hrr_inner]
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
          realSpinorE0Plus]
      have hc1 : (⟪(diagRealSpinor N r 1).1, ψ.1⟫_ℂ).re = ((ψ.1 r r).ofLp 1).im := by
        rw [diagRealSpinor_coe, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, hrr_inner]
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
          realSpinorE0Minus]
      have hrr := hJ r r
      have h0im : ((ψ.1 r r).ofLp 0).im = 0 := by
        have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ (v.ofLp 0).im) hrr
        simp [pauliRealConj_apply] at h0; linarith
      have h1re : ((ψ.1 r r).ofLp 1).re = 0 := by
        have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ (v.ofLp 1).re) hrr
        simp [pauliRealConj_apply] at h1; linarith
      rw [hS_eval, hdiag_sum, Finset.sum_eq_zero (fun p _ ↦ Finset.sum_eq_zero fun t _ ↦ by
        rw [hoff0 p t, smul_zero]), add_zero, hc0, hc1]
      ext k; fin_cases k
      · simp [realSpinorE0Plus, realSpinorE0Minus, Complex.ext_iff, h0im]
      · simp [realSpinorE0Plus, realSpinorE0Minus, Complex.ext_iff, h1re]
    · have hne : r ≠ c := ne_of_lt hlt
      let p₀ : UpperPair N := ⟨(r, c), hlt⟩
      have hdiag0 : ∀ i : Fin N, ∀ s : Fin 2, (diagRealSpinor N i s).1 r c = 0 := fun i s ↦ by
        by_cases hir : i = r
        · subst hir; simp [diagRealSpinor, Matrix.stdBasis_eq_single, hne]
        · simp [diagRealSpinor, Matrix.stdBasis_eq_single, hir]
      have hoff_ne : ∀ p : UpperPair N, p ≠ p₀ → ∀ t : Fin 4,
          (offDiagRealSpinor N p t).1 r c = 0 := fun p hp t ↦ by
        have h1 : ¬(p.1.1 = r ∧ p.1.2 = c) :=
          fun ⟨ha, hb⟩ ↦ hp (Subtype.ext (Prod.ext ha hb))
        have h2 : ¬(p.1.2 = r ∧ p.1.1 = c) :=
          fun ⟨ha, hb⟩ ↦ lt_asymm hlt (hb ▸ ha ▸ p.2)
        fin_cases t <;> simp [offDiagRealSpinor, symMatUnit, skewMatUnit, h1, h2]
      have hsym_inner : ∀ v : EuclideanSpace ℂ (Fin 2),
          ⟪matTensor (symMatUnit N p₀) v, ψ.1⟫_ℂ =
            ((Real.sqrt 2)⁻¹ : ℂ) * (⟪v, ψ.1 r c⟫_ℂ + ⟪v, ψ.1 c r⟫_ℂ) := fun v ↦ by
        simp only [frobenius_inner_apply, matTensor_apply, symMatUnit, Matrix.smul_apply,
          Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
        have hsum_i : ∀ i : Fin N, i ≠ r → i ≠ c →
            ∑ j : Fin N, ⟪(((Real.sqrt 2)⁻¹ : ℂ) * ((if r = i ∧ c = j then 1 else 0) +
              if c = i ∧ r = j then 1 else 0)) • v, ψ.1 i j⟫_ℂ = 0 :=
          fun i hir hic ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hir.symm, hic.symm]
        rw [Finset.sum_eq_add r c hne (fun i _ hir ↦ hsum_i i hir.1 hir.2) (by simp) (by simp),
          Finset.sum_eq_single c (fun j _ hjc ↦ by simp [hjc.symm, hne.symm])
            (fun hc ↦ absurd (Finset.mem_univ c) hc),
          Finset.sum_eq_single r (fun j _ hjr ↦ by simp [hjr.symm, hne])
            (fun hr ↦ absurd (Finset.mem_univ r) hr)]
        simp [hne, hne.symm, inner_smul_left, mul_add]
      have hskew_inner : ∀ v : EuclideanSpace ℂ (Fin 2),
          ⟪matTensor (skewMatUnit N p₀) v, ψ.1⟫_ℂ =
            ((Real.sqrt 2)⁻¹ : ℂ) * (⟪v, ψ.1 r c⟫_ℂ - ⟪v, ψ.1 c r⟫_ℂ) := fun v ↦ by
        simp only [frobenius_inner_apply, matTensor_apply, skewMatUnit, Matrix.smul_apply,
          Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
        have hsum_i : ∀ i : Fin N, i ≠ r → i ≠ c →
            ∑ j : Fin N, ⟪(((Real.sqrt 2)⁻¹ : ℂ) * ((if r = i ∧ c = j then 1 else 0) -
              if c = i ∧ r = j then 1 else 0)) • v, ψ.1 i j⟫_ℂ = 0 :=
          fun i hir hic ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hir.symm, hic.symm]
        rw [Finset.sum_eq_add r c hne (fun i _ hir ↦ hsum_i i hir.1 hir.2) (by simp) (by simp),
          Finset.sum_eq_single c (fun j _ hjc ↦ by simp [hjc.symm, hne.symm])
            (fun hc ↦ absurd (Finset.mem_univ c) hc),
          Finset.sum_eq_single r (fun j _ hjr ↦ by simp [hjr.symm, hne])
            (fun hr ↦ absurd (Finset.mem_univ r) hr)]
        simp [hne, hne.symm, inner_smul_left, mul_sub]; ring
      have hsym_rc : symMatUnit N p₀ r c = ((Real.sqrt 2)⁻¹ : ℂ) := by
        simp [symMatUnit, p₀, hne.symm]
      have hskew_rc : skewMatUnit N p₀ r c = ((Real.sqrt 2)⁻¹ : ℂ) := by
        simp [skewMatUnit, p₀, hne.symm]
      have hsqrt_real : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) * 2 = 1 := by
        exact_mod_cast sqrt2_inv_sq_mul_two
      have hsqrt_cancel : ∀ a : ℝ, (Real.sqrt 2)⁻¹ * (2 * a) * (Real.sqrt 2)⁻¹ = a :=
        fun a ↦ by linear_combination a * hsqrt_real
      have hre0 : (⟪matTensor (symMatUnit N p₀) realSpinorE0Plus, ψ.1⟫_ℂ).re *
          (Real.sqrt 2)⁻¹ = ((ψ.1 r c).ofLp 0).re := by
        rw [hsym_inner, hJ r c, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
          show (⟪realSpinorE0Plus, ψ.1 r c⟫_ℂ + ⟪realSpinorE0Plus, pauliRealConj (ψ.1 r c)⟫_ℂ).re =
            2 * ((ψ.1 r c).ofLp 0).re by
              simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
                realSpinorE0Plus, pauliRealConj_apply]; ring]
        exact hsqrt_cancel _
      have hre1 : (⟪matTensor (symMatUnit N p₀) realSpinorE0Minus, ψ.1⟫_ℂ).re *
          (Real.sqrt 2)⁻¹ = ((ψ.1 r c).ofLp 1).im := by
        rw [hsym_inner, hJ r c, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
          show (⟪realSpinorE0Minus, ψ.1 r c⟫_ℂ +
              ⟪realSpinorE0Minus, pauliRealConj (ψ.1 r c)⟫_ℂ).re = 2 * ((ψ.1 r c).ofLp 1).im by
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
              realSpinorE0Minus, pauliRealConj_apply]; ring]
        exact hsqrt_cancel _
      have hre2 : (⟪matTensor (skewMatUnit N p₀) realSpinorE1Plus, ψ.1⟫_ℂ).re *
          (Real.sqrt 2)⁻¹ = ((ψ.1 r c).ofLp 0).im := by
        rw [hskew_inner, hJ r c, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
          show (⟪realSpinorE1Plus, ψ.1 r c⟫_ℂ - ⟪realSpinorE1Plus, pauliRealConj (ψ.1 r c)⟫_ℂ).re =
            2 * ((ψ.1 r c).ofLp 0).im by
              simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
                realSpinorE1Plus, pauliRealConj_apply]; ring]
        exact hsqrt_cancel _
      have hre3 : (⟪matTensor (skewMatUnit N p₀) realSpinorE1Minus, ψ.1⟫_ℂ).re *
          (Real.sqrt 2)⁻¹ = ((ψ.1 r c).ofLp 1).re := by
        rw [hskew_inner, hJ r c, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
          show (⟪realSpinorE1Minus, ψ.1 r c⟫_ℂ -
              ⟪realSpinorE1Minus, pauliRealConj (ψ.1 r c)⟫_ℂ).re = 2 * ((ψ.1 r c).ofLp 1).re by
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
              realSpinorE1Minus, pauliRealConj_apply]; ring]
        exact hsqrt_cancel _
      rw [hS_eval, Finset.sum_eq_zero (fun i _ ↦ Finset.sum_eq_zero fun s _ ↦ by
          rw [hdiag0 i s, smul_zero]), zero_add,
        Finset.sum_eq_single p₀ (fun p _ hp ↦ Finset.sum_eq_zero fun t _ ↦ by
          rw [hoff_ne p hp t, smul_zero]) (fun hp₀ ↦ absurd (Finset.mem_univ p₀) hp₀),
        Fin.sum_univ_four]
      simp only [offDiagRealSpinor, hsym_rc, hskew_rc, matTensor_apply, smul_smul]
      simp_rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
      rw [hre0, hre1, hre2, hre3]
      ext k; fin_cases k <;>
        simp [realSpinorE0Plus, realSpinorE0Minus, realSpinorE1Plus, realSpinorE1Minus,
          Complex.ext_iff]
  refine Subtype.ext (Matrix.ext fun r c ↦ ?_)
  rcases le_or_gt r c with hrc | hcr
  · exact (hle r c hrc).symm
  · have hS_J : (matTensorConj N pauliRealConj S.1) r c = S.1 r c :=
      congrArg (fun X : Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)) ↦ X r c)
        ((mem_realFermionSubspace_iff N S.1).mp S.2)
    have hψ_J : (matTensorConj N pauliRealConj ψ.1) r c = ψ.1 r c :=
      congrArg (fun X : Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)) ↦ X r c)
        ((mem_realFermionSubspace_iff N ψ.1).mp ψ.2)
    rw [← hψ_J, ← hS_J, matTensorConj_apply, matTensorConj_apply, hle c r hcr.le]

/-- Canonical `ℝ`-basis of `realFermionSubspace N` indexed by `RealPairIdx N`. -/
def stdRealBlockBasis (N : ℕ) :
    Module.Basis (RealPairIdx N) ℝ (realFermionSubspace N) :=
  Module.Basis.ofRepr
    (LinearEquiv.ofLinearMap
      { toFun := fun ψ ↦
          Finsupp.onFinset Finset.univ (fun q ↦ (⟪(stdRealVec N q).1, ψ.1⟫_ℂ).re)
            (fun _ _ ↦ Finset.mem_univ _)
        map_add' := fun ψ₁ ψ₂ ↦ by ext q; simp [inner_add_right]
        map_smul' := fun r ψ ↦ by
          ext q
          change (⟪(stdRealVec N q).1, ((r : ℂ) • ψ.1)⟫_ℂ).re =
            r * (⟪(stdRealVec N q).1, ψ.1⟫_ℂ).re
          rw [inner_smul_right, Complex.re_ofReal_mul] }
      { toFun := fun c ↦ ∑ q : RealPairIdx N, c q • stdRealVec N q
        map_add' := fun c d ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by simp [smul_smul, Finset.smul_sum] }
      (LinearMap.ext fun c ↦ by
        ext q₀
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.onFinset_apply,
          Submodule.coe_sum, SetLike.val_smul, inner_sum, Complex.re_sum, LinearMap.id_apply]
        rw [Finset.sum_eq_single q₀]
        · change (⟪(stdRealVec N q₀).1, ((c q₀ : ℂ) • (stdRealVec N q₀).1)⟫_ℂ).re = c q₀
          rw [inner_smul_right, Complex.re_ofReal_mul, real_inner_stdRealVec]; simp
        · intro q _ hq
          change (⟪(stdRealVec N q₀).1, ((c q : ℂ) • (stdRealVec N q).1)⟫_ℂ).re = 0
          rw [inner_smul_right, Complex.re_ofReal_mul, real_inner_stdRealVec]; simp [hq.symm]
        · exact fun h ↦ absurd (Finset.mem_univ q₀) h)
      (LinearMap.ext fun ψ ↦ (eq_sum_stdRealVec ψ).symm))

/-- Evaluation of `stdRealBlockBasis N` on `q : RealPairIdx N`. -/
theorem stdRealBlockBasis_apply (N : ℕ) (q : RealPairIdx N) :
    stdRealBlockBasis N q = stdRealVec N q := by
  change (stdRealBlockBasis N).repr.symm (Finsupp.single q 1) = stdRealVec N q
  change ∑ q' : RealPairIdx N, (Finsupp.single q (1 : ℝ)) q' • stdRealVec N q' = _
  rw [Finset.sum_eq_single q (fun q' _ hq ↦ by simp [hq.symm])
    (fun h ↦ absurd (Finset.mem_univ q) h)]
  simp

private def realPairSigmaEquiv (N : ℕ) : RealPairIdx N ≃ (Fin N × Fin N) × Fin 2 where
  toFun
    | .inl (i, s) => ((i, i), s)
    | .inr (p, 0) => ((p.1.1, p.1.2), 0)
    | .inr (p, 1) => ((p.1.1, p.1.2), 1)
    | .inr (p, 2) => ((p.1.2, p.1.1), 0)
    | .inr (p, _) => ((p.1.2, p.1.1), 1)
  invFun q :=
    if h : q.1.1 = q.1.2 then .inl (q.1.1, q.2)
    else if hlt : q.1.1 < q.1.2 then .inr (⟨q.1, hlt⟩, if q.2 = 0 then 0 else 1)
    else .inr (⟨(q.1.2, q.1.1), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)⟩,
      if q.2 = 0 then 2 else 3)
  left_inv q := by
    rcases q with ⟨i, s⟩ | ⟨⟨⟨i, j⟩, hij⟩, t⟩
    · simp
    · fin_cases t <;> simp [ne_of_lt hij, hij, (ne_of_lt hij).symm, lt_asymm hij]
  right_inv q := by
    rcases q with ⟨⟨i, j⟩, s⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · fin_cases s <;> simp [ne_of_lt hij, hij]
    · fin_cases s <;> simp
    · fin_cases s <;> simp [ne_of_gt hji, lt_asymm hji]

/-- Equivalence between `RealPairIdx N` and `Fin (2 * N ^ 2)`. -/
def realPairEquiv (N : ℕ) : RealPairIdx N ≃ Fin (2 * N ^ 2) :=
  (realPairSigmaEquiv N).trans
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin 2))).trans
      (finProdFinEquiv.trans (finCongr (by ring : N * N * 2 = 2 * N ^ 2))))

/-- Canonical `H`-independent orthonormal `ℝ`-basis of `realFermionSubspace N`. -/
def stdRealFermionBasis (N : ℕ) : Module.Basis (Fin (2 * N ^ 2)) ℝ (realFermionSubspace N) :=
  (stdRealBlockBasis N).reindex (realPairEquiv N)

/-- Evaluation of `stdRealFermionBasis N` at index `i : Fin (2 * N ^ 2)`. -/
theorem stdRealFermionBasis_apply (N : ℕ) (i : Fin (2 * N ^ 2)) :
    stdRealFermionBasis N i = stdRealVec N ((realPairEquiv N).symm i) := by
  rw [stdRealFermionBasis, Module.Basis.reindex_apply, stdRealBlockBasis_apply]

/-- Orthonormality of `stdRealFermionBasis N` with respect to `Re ⟪·, ·⟫_ℂ`. -/
theorem stdRealFermionBasis_orthonormal (N : ℕ) (i j : Fin (2 * N ^ 2)) :
    (⟪(stdRealFermionBasis N i).1, (stdRealFermionBasis N j).1⟫_ℂ).re =
      if i = j then 1 else 0 := by
  simp only [stdRealFermionBasis_apply, real_inner_stdRealVec]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, (realPairEquiv N).symm.injective.ne hij]

end ReducedFermionicBasis

end Papers.arxiv_2405_05056
end
