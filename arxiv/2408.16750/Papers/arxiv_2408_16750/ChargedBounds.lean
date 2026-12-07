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

public import PaperLib.InformationTheory.QuantumChannel.UnitalEntropy
public import Papers.arxiv_2408_16750.DisjointIntervalLightcone
public import Papers.arxiv_2408_16750.IntermediateCoreDephase
public import Papers.arxiv_2408_16750.IntermediateLightcone
public import Papers.arxiv_2408_16750.StaircaseChannel

/-!
# Entanglement Entropy Upper Bound for Charged Dual-Unitary Circuits

This module proves the intermediate-time entanglement entropy upper bound for charged dual-unitary
circuits (`arXiv:2408.16750v3`) under standard Lean axioms by applying soliton-charge block
dephasing to the Fig. 3 intermediate-time transfer-matrix factorization of the two-interval
reduced density matrix.

## Main declarations

* `Papers.arxiv_2408_16750.strippedChargeProj`,
  `Papers.arxiv_2408_16750.isCompleteOrthProjFamily_strippedChargeProj`,
  `Papers.arxiv_2408_16750.blockDephase_strippedChargeProj_apply`: product soliton-charge
  projector family on `StrippedConfig l d` and its factorization on maximally mixed decoupled
  wires.
* `Papers.arxiv_2408_16750.bipartiteMap_foldedDephase_eq_blockDephase`,
  `Papers.arxiv_2408_16750.bipartiteMap_foldedDephase_transfer_pow`: equivalence between
  bipartite folded soliton dephasing and product block dephasing, and its invariance under
  iterated left and right spatial transfer matrices.
* `Papers.arxiv_2408_16750.dephasedTargetState`,
  `Papers.arxiv_2408_16750.isDensityMatrix_dephasedTargetState`,
  `Papers.arxiv_2408_16750.vonNeumannEntropy_dephasedTargetState`: stripped soliton-dephased
  target density matrix and its exact von Neumann entropy.
* `Papers.arxiv_2408_16750.exists_stripped_blockDephase_eq_dephasedTargetState`: unitary
  equivalence of the soliton-dephased intermediate-time reduced density matrix to
  `dephasedTargetState`.
* `Papers.arxiv_2408_16750.theorem2_charged_entanglement_bound`,
  `Papers.arxiv_2408_16750.theorem2_charged_entanglement_bound_of_transpose_eq`: intermediate-
  time charged dual-unitary entanglement entropy upper bound.

## Source correspondence

* Charged dual-unitary entanglement upper bound: `\label{thm:thm2}`, `\label{sec:app1}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_16750

open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator

/-! ### 1. Product Soliton-Dephasing Channel on `StrippedConfig l d` -/

/-- Product soliton-charge projector on `StrippedConfig l d`, acting as the identity on the
`2 * l` decoupled wires and as `PL (ab.1 i)` (resp. `PR (ab.2 j)`) on the left (resp. right)
active wires. -/
def strippedChargeProj {d mL mR : ℕ}
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ)
    (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ) (l : ℕ)
    (ab : (Fin l → Fin mL) × (Fin l → Fin mR)) :
    Matrix (StrippedConfig l d) (StrippedConfig l d) ℂ :=
  (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ) ⊗ₖ
    (Matrix.piKronecker (fun i ↦ PL (ab.1 i)) ⊗ₖ Matrix.piKronecker (fun j ↦ PR (ab.2 j)))

theorem strippedChargeProj_def {d mL mR : ℕ}
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ)
    (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ) (l : ℕ)
    (ab : (Fin l → Fin mL) × (Fin l → Fin mR)) :
    strippedChargeProj PL PR l ab =
      (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ) ⊗ₖ
        (Matrix.piKronecker (fun i ↦ PL (ab.1 i)) ⊗ₖ
          Matrix.piKronecker (fun j ↦ PR (ab.2 j))) := by
  rfl

@[simp] theorem strippedChargeProj_apply {d mL mR : ℕ}
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ)
    (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ) (l : ℕ)
    (ab : (Fin l → Fin mL) × (Fin l → Fin mR))
    (p q : StrippedConfig l d) :
    strippedChargeProj PL PR l ab p q =
      (if p.1 = q.1 then (1 : ℂ) else 0) *
        ((∏ i : Fin l, PL (ab.1 i) (p.2.1 i) (q.2.1 i)) *
          (∏ j : Fin l, PR (ab.2 j) (p.2.2 j) (q.2.2 j))) := by
  simp [strippedChargeProj_def, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.piKronecker_apply]

private lemma isCompleteOrthProjFamily_prod_kronecker {α β ι₁ ι₂ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι₁] [Fintype ι₂]
    {P₁ : ι₁ → Matrix α α ℂ} {P₂ : ι₂ → Matrix β β ℂ}
    (h₁ : Matrix.IsCompleteOrthProjFamily P₁) (h₂ : Matrix.IsCompleteOrthProjFamily P₂) :
    Matrix.IsCompleteOrthProjFamily (fun ab : ι₁ × ι₂ ↦ P₁ ab.1 ⊗ₖ P₂ ab.2) where
  isHermitian ab := by
    change (P₁ ab.1 ⊗ₖ P₂ ab.2)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, (h₁.isHermitian ab.1).eq, (h₂.isHermitian ab.2).eq]
  mul_self ab := by
    rw [← Matrix.mul_kronecker_mul, h₁.mul_self ab.1, h₂.mul_self ab.2]
  mul_eq_zero_of_ne {ab₁ ab₂} hne := by
    rw [← Matrix.mul_kronecker_mul]
    by_cases h : ab₁.1 = ab₂.1
    · rw [h₂.mul_eq_zero_of_ne (fun h' ↦ hne (Prod.ext h h')), Matrix.kronecker_zero]
    · rw [h₁.mul_eq_zero_of_ne h, Matrix.zero_kronecker]
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    ext p q
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hp1 := congr_fun (congr_fun h₁.sum_eq_one p.1) q.1
    have hp2 := congr_fun (congr_fun h₂.sum_eq_one p.2) q.2
    simp only [Matrix.sum_apply, Matrix.one_apply] at hp1 hp2
    rw [hp1, hp2]
    rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
    by_cases h1 : p₁ = q₁ <;> by_cases h2 : p₂ = q₂ <;> simp [h1, h2]

private lemma isCompleteOrthProjFamily_one_kronecker {α β ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]
    {Q : ι → Matrix β β ℂ} (hQ : Matrix.IsCompleteOrthProjFamily Q) :
    Matrix.IsCompleteOrthProjFamily (fun a : ι ↦ (1 : Matrix α α ℂ) ⊗ₖ Q a) where
  isHermitian a := by
    change ((1 : Matrix α α ℂ) ⊗ₖ Q a)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (hQ.isHermitian a).eq]
  mul_self a := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hQ.mul_self a]
  mul_eq_zero_of_ne {a b} hne := by
    rw [← Matrix.mul_kronecker_mul, hQ.mul_eq_zero_of_ne hne, Matrix.kronecker_zero]
  sum_eq_one := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ← Finset.mul_sum]
    have hq := congr_fun (congr_fun hQ.sum_eq_one p.2) q.2
    simp only [Matrix.sum_apply, Matrix.one_apply] at hq
    rw [hq]
    rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
    by_cases h1 : p₁ = q₁ <;> by_cases h2 : p₂ = q₂ <;> simp [h1, h2]

/-- The product soliton-charge projectors `strippedChargeProj PL PR l` form a complete orthogonal
projector family on `StrippedConfig l d`. -/
theorem isCompleteOrthProjFamily_strippedChargeProj {d mL mR : ℕ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ}
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hL : IsCompleteProjSet PL) (hR : IsCompleteProjSet PR) (l : ℕ) :
    Matrix.IsCompleteOrthProjFamily (strippedChargeProj PL PR l) :=
  isCompleteOrthProjFamily_one_kronecker
    (isCompleteOrthProjFamily_prod_kronecker
      (isCompleteOrthProjFamily_piKronecker hL l)
      (isCompleteOrthProjFamily_piKronecker hR l))

/-- Block dephasing with `strippedChargeProj PL PR l` preserves the maximally mixed decoupled-wire
factor and acts as the product soliton block dephasing on the active wires. -/
theorem blockDephase_strippedChargeProj_apply {d mL mR : ℕ} (hd : 1 ≤ d)
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ)
    (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ) (l : ℕ)
    (Y : Matrix ((Fin l → Fin d) × (Fin l → Fin d))
      ((Fin l → Fin d) × (Fin l → Fin d)) ℂ) :
    Matrix.blockDephase (strippedChargeProj PL PR l)
      ((((d : ℝ) ^ (2 * l))⁻¹ •
          (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ)) ⊗ₖ Y) =
      (((d : ℝ) ^ (2 * l))⁻¹ •
          (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ)) ⊗ₖ
        Matrix.blockDephase
          (fun ab : (Fin l → Fin mL) × (Fin l → Fin mR) ↦
            Matrix.piKronecker (fun i ↦ PL (ab.1 i)) ⊗ₖ
              Matrix.piKronecker (fun j ↦ PR (ab.2 j))) Y := by
  let I : Matrix ((Fin l → Fin d) × (Fin l → Fin d))
      ((Fin l → Fin d) × (Fin l → Fin d)) ℂ := 1
  let Q : (Fin l → Fin mL) × (Fin l → Fin mR) →
      Matrix ((Fin l → Fin d) × (Fin l → Fin d)) ((Fin l → Fin d) × (Fin l → Fin d)) ℂ :=
    fun ab ↦ Matrix.piKronecker (fun i ↦ PL (ab.1 i)) ⊗ₖ
      Matrix.piKronecker (fun j ↦ PR (ab.2 j))
  have htrI : I.trace = (d : ℂ) ^ (2 * l) := by
    simp [I, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, two_mul, pow_add]
  have hpow_ne : ((d : ℂ) ^ (2 * l)) ≠ 0 :=
    pow_ne_zero (2 * l) (Nat.cast_ne_zero.mpr (by omega))
  have htr_scaled : (I * (((d : ℝ) ^ (2 * l))⁻¹ • I)).trace = 1 := by
    rw [Matrix.one_mul, Matrix.trace_smul, htrI, RCLike.real_smul_eq_coe_mul]
    push_cast
    exact inv_mul_cancel₀ hpow_ne
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [Matrix.blockDephase_def, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  change (if (I ⊗ₖ Q ab).trace = 0 then (0 : ℂ)
      else (I ⊗ₖ Q ab).trace⁻¹ * ((I ⊗ₖ Q ab) * ((((d : ℝ) ^ (2 * l))⁻¹ • I) ⊗ₖ Y)).trace) *
      (I p₁ q₁ * Q ab p₂ q₂) =
    ((((d : ℝ) ^ (2 * l))⁻¹ : ℝ) : ℂ) * I p₁ q₁ *
      ((if (Q ab).trace = 0 then (0 : ℂ) else (Q ab).trace⁻¹ * (Q ab * Y).trace) * Q ab p₂ q₂)
  rw [Matrix.trace_kronecker I (Q ab), htrI, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker (I * (((d : ℝ) ^ (2 * l))⁻¹ • I)) (Q ab * Y), htr_scaled, one_mul]
  by_cases h0 : (Q ab).trace = 0
  · simp [h0]
  · have hne : (d : ℂ) ^ (2 * l) * (Q ab).trace ≠ 0 := mul_ne_zero hpow_ne h0
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
      mul_inv]
    push_cast; ring

private lemma blockDephase_kronecker_aux {ι₁ ι₂ α β : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype α] [Fintype β]
    (P₁ : ι₁ → Matrix α α ℂ) (P₂ : ι₂ → Matrix β β ℂ)
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    Matrix.blockDephase (fun ab : ι₁ × ι₂ ↦ P₁ ab.1 ⊗ₖ P₂ ab.2) (A ⊗ₖ B) =
      Matrix.blockDephase P₁ A ⊗ₖ Matrix.blockDephase P₂ B := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.blockDephase_def, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type (α₁ := ι₁), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [Matrix.trace_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  by_cases h1 : (P₁ i₁).trace = 0
  · simp [h1]
  · by_cases h2 : (P₂ i₂).trace = 0
    · simp [h2]
    · simp only [mul_eq_zero, h1, h2, or_self, ↓reduceIte, mul_inv]; ring

/-- On bipartite operators, the folded soliton-dephasing superoperator coincides with product
block dephasing in the tensor-power left and right charge projector basis. -/
theorem bipartiteMap_foldedDephase_eq_blockDephase {d mL mR : ℕ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ}
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hL : IsCompleteProjSet PL) (hR : IsCompleteProjSet PR) (l : ℕ)
    (Y : Matrix ((Fin l → Fin d) × (Fin l → Fin d))
      ((Fin l → Fin d) × (Fin l → Fin d)) ℂ) :
    bipartiteMap (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PL)
      (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PR) Y =
    Matrix.blockDephase
      (fun ab : (Fin l → Fin mL) × (Fin l → Fin mR) ↦
        Matrix.piKronecker (fun i ↦ PL (ab.1 i)) ⊗ₖ
          Matrix.piKronecker (fun j ↦ PR (ab.2 j))) Y := by
  let F : (Fin l → Fin mL) × (Fin l → Fin mR) →
      Matrix ((Fin l → Fin d) × (Fin l → Fin d)) ((Fin l → Fin d) × (Fin l → Fin d)) ℂ :=
    fun ab ↦ Matrix.piKronecker (fun i ↦ PL (ab.1 i)) ⊗ₖ
      Matrix.piKronecker (fun j ↦ PR (ab.2 j))
  have hprod : ∀ A B : Matrix (Fin l → Fin d) (Fin l → Fin d) ℂ,
      bipartiteMap (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PL)
        (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PR) (A ⊗ₖ B) =
        Matrix.blockDephase F (A ⊗ₖ B) := fun A B ↦ by
    rw [bipartiteMap_kronecker, ← opToFolded_piBlockDephase hL l A,
      ← opToFolded_piBlockDephase hR l B, foldedToOp_opToFolded, foldedToOp_opToFolded,
      piBlockDephase_def, piBlockDephase_def, ← blockDephase_kronecker_aux]
  have hlinL : ∀ f : (Fin l → Fin d) →
        Matrix ((Fin l → Fin d) × (Fin l → Fin d)) ((Fin l → Fin d) × (Fin l → Fin d)) ℂ,
      bipartiteMap (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PL)
        (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PR) (∑ i, f i) =
      ∑ i, bipartiteMap (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PL)
        (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PR) (f i) := fun f ↦ by
    ext a b
    simp only [bipartiteMap_def, foldedToOpBip_apply, Matrix.sum_apply, Matrix.mulVec,
      dotProduct, opToFoldedBip_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hlinR : ∀ f : (Fin l → Fin d) →
        Matrix ((Fin l → Fin d) × (Fin l → Fin d)) ((Fin l → Fin d) × (Fin l → Fin d)) ℂ,
      Matrix.blockDephase F (∑ i, f i) = ∑ i, Matrix.blockDephase F (f i) := fun f ↦ by
    ext a b
    simp only [Matrix.blockDephase_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_sum, Matrix.trace_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    by_cases h0 : (F ab).trace = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [matrix_eq_sum_kronecker Y]
  conv_rhs => rw [matrix_eq_sum_kronecker Y]
  rw [hlinL, hlinR]
  refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
  rw [hlinL, hlinR]
  refine Finset.sum_congr rfl fun q₁ _ ↦ hprod _ _

/-- Invariance of bipartite folded soliton dephasing under arbitrary powers of the normalized left
and right spatial transfer matrices of a charged dual-unitary circuit. -/
theorem bipartiteMap_foldedDephase_transfer_pow {d mL mR : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ}
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hC : IsChargedDualUnitary U PL PR) (l p : ℕ)
    (X : Matrix ((Fin l → Fin d) × (Fin l → Fin d))
      ((Fin l → Fin d) × (Fin l → Fin d)) ℂ) :
    bipartiteMap
      (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PL)
      (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PR)
      (bipartiteMap (((d : ℂ)⁻¹ • leftTransferMatrix U l) ^ p)
        (((d : ℂ)⁻¹ • rightTransferMatrix U l) ^ p) X) =
    bipartiteMap
      (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PL)
      (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PR) X := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstepL :
      (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PL) *
        ((d : ℂ)⁻¹ • leftTransferMatrix U l) =
      Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PL := by
    rw [Matrix.mul_smul, (leftTransferMatrix_mul_piKronecker_foldedDephase hC l).2,
      smul_smul, inv_mul_cancel₀ hd_ne, one_smul]
  have hstepR :
      (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PR) *
        ((d : ℂ)⁻¹ • rightTransferMatrix U l) =
      Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PR := by
    rw [rightTransferMatrix_def, Matrix.mul_smul,
      (leftTransferMatrix_mul_piKronecker_foldedDephase hC.swapGate_conj l).2,
      smul_smul, inv_mul_cancel₀ hd_ne, one_smul]
  have hpowL : ∀ n : ℕ,
      (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PL) *
        ((d : ℂ)⁻¹ • leftTransferMatrix U l) ^ n =
      Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PL := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mul_assoc, ih, hstepL]
  have hpowR : ∀ n : ℕ,
      (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PR) *
        ((d : ℂ)⁻¹ • rightTransferMatrix U l) ^ n =
      Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PR := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mul_assoc, ih, hstepR]
  rw [← bipartiteMap_comp, hpowL p, hpowR p]

/-! ### 2. Dephased Target State and Intermediate-Time Entropy Bound -/

/-- Stripped soliton-dephased target state consisting of `2 * l` decoupled maximally mixed qudits,
`2 * l - 2 * k` unpaired active maximally mixed qudits, and `k` charge-dephased Bell pairs. -/
noncomputable def dephasedTargetState {d mL mR : ℕ}
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ)
    (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ) (l k : ℕ) :
    Matrix (((Fin l → Fin d) × (Fin l → Fin d)) ×
        ((Fin (2 * l - 2 * k) → Fin d) × (Fin k → Fin d × Fin d)))
      (((Fin l → Fin d) × (Fin l → Fin d)) ×
        ((Fin (2 * l - 2 * k) → Fin d) × (Fin k → Fin d × Fin d))) ℂ :=
  (((d : ℝ) ^ (2 * l))⁻¹ •
      (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ)) ⊗ₖ
    ((Matrix.piKronecker fun _ : Fin (2 * l - 2 * k) ↦
        ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))) ⊗ₖ
      (Matrix.piKronecker fun _ : Fin k ↦ dephasedPairState PL PR))

theorem dephasedTargetState_def {d mL mR : ℕ}
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ)
    (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ) (l k : ℕ) :
    dephasedTargetState PL PR l k =
      (((d : ℝ) ^ (2 * l))⁻¹ •
          (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ)) ⊗ₖ
        ((Matrix.piKronecker fun _ : Fin (2 * l - 2 * k) ↦
            ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))) ⊗ₖ
          (Matrix.piKronecker fun _ : Fin k ↦ dephasedPairState PL PR)) := by
  rfl

private lemma isDensityMatrix_inv_smul_one_single {d : ℕ} (hd : 1 ≤ d) :
    ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr
    ⟨Matrix.PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg d)), ?_⟩
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, RCLike.real_smul_eq_coe_mul]
  push_cast
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

private lemma isDensityMatrix_inv_pow_smul_one_pair {d l : ℕ} (hd : 1 ≤ d) :
    (((d : ℝ) ^ (2 * l))⁻¹ •
      (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ)).IsDensityMatrix := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine Matrix.isDensityMatrix_iff.mpr
    ⟨Matrix.PosSemidef.one.smul (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg d) _)), ?_⟩
  rw [Matrix.trace_smul, Matrix.trace_one, RCLike.real_smul_eq_coe_mul]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, two_mul, pow_add]
  push_cast
  exact inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero l hd_ne) (pow_ne_zero l hd_ne))

private lemma vonNeumannEntropy_inv_smul_one_single {d : ℕ} (hd : 1 ≤ d) :
    ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)).vonNeumannEntropy = Real.log d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Matrix.isHermitian_one.vonNeumannEntropy_smul, Matrix.vonNeumannEntropy_one, mul_zero,
    zero_add, Real.negMulLog, Real.log_inv, Matrix.trace_one, Fintype.card_fin]
  simp only [RCLike.re_to_complex, Complex.natCast_re]
  field_simp [hd_pos.ne']

private lemma vonNeumannEntropy_inv_pow_smul_one_pair {d l : ℕ} (hd : 1 ≤ d) :
    (((d : ℝ) ^ (2 * l))⁻¹ •
      (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ)).vonNeumannEntropy =
      2 * (l : ℝ) * Real.log d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_ne : (d : ℝ) ^ (2 * l) ≠ 0 := pow_ne_zero (2 * l) hd_pos.ne'
  have htr : (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ).trace =
      (((d : ℝ) ^ (2 * l) : ℝ) : ℂ) := by
    simp [Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, two_mul, pow_add]
  rw [Matrix.isHermitian_one.vonNeumannEntropy_smul, Matrix.vonNeumannEntropy_one, mul_zero,
    zero_add, Real.negMulLog, Real.log_inv, Real.log_pow, htr, RCLike.re_to_complex,
    Complex.ofReal_re]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hpow_ne]

/-- `dephasedTargetState PL PR l k` is a valid density matrix whenever `1 ≤ d` and `PL`, `PR` are
complete orthogonal projector sets. -/
theorem isDensityMatrix_dephasedTargetState {d mL mR : ℕ} (hd : 1 ≤ d)
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ}
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hL : IsCompleteProjSet PL) (hR : IsCompleteProjSet PR) (l k : ℕ) :
    (dephasedTargetState PL PR l k).IsDensityMatrix :=
  isDensityMatrix_kronecker (isDensityMatrix_inv_pow_smul_one_pair hd)
    (isDensityMatrix_kronecker
      (isDensityMatrix_piKronecker fun _ ↦ isDensityMatrix_inv_smul_one_single hd)
      (isDensityMatrix_piKronecker fun _ ↦ isDensityMatrix_dephasedPairState hd hL hR))

/-- Exact von Neumann entropy of `dephasedTargetState PL PR l k` for `k ≤ l`. -/
theorem vonNeumannEntropy_dephasedTargetState {d mL mR : ℕ} (hd : 1 ≤ d)
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ}
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hL : IsCompleteProjSet PL) (hR : IsCompleteProjSet PR) {l k : ℕ} (hk : k ≤ l) :
    (dephasedTargetState PL PR l k).vonNeumannEntropy =
      4 * (l : ℝ) * Real.log d - (k : ℝ) * bellChargeMutualInfo PL PR := by
  have h1 : ∀ _ : Fin (2 * l - 2 * k),
      ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)).IsDensityMatrix := fun _ ↦
    isDensityMatrix_inv_smul_one_single hd
  have h2 : ∀ _ : Fin k, (dephasedPairState PL PR).IsDensityMatrix := fun _ ↦
    isDensityMatrix_dephasedPairState hd hL hR
  rw [dephasedTargetState_def,
    vonNeumannEntropy_kronecker_of_isDensityMatrix (isDensityMatrix_inv_pow_smul_one_pair hd)
      (isDensityMatrix_kronecker (isDensityMatrix_piKronecker h1)
        (isDensityMatrix_piKronecker h2)),
    vonNeumannEntropy_inv_pow_smul_one_pair hd,
    vonNeumannEntropy_kronecker_of_isDensityMatrix (isDensityMatrix_piKronecker h1)
      (isDensityMatrix_piKronecker h2),
    vonNeumannEntropy_piKronecker_of_isDensityMatrix h1,
    vonNeumannEntropy_piKronecker_of_isDensityMatrix h2]
  simp only [vonNeumannEntropy_inv_smul_one_single hd,
    vonNeumannEntropy_dephasedPairState hd hL hR, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega : 2 * k ≤ 2 * l), Nat.cast_mul, Nat.cast_mul]
  push_cast; ring

/-- After unitary stripping of the decoupled wires, applying `strippedChargeProj` block dephasing
to the intermediate-time reduced density matrix yields `dephasedTargetState` up to a wire
permutation. -/
theorem exists_stripped_blockDephase_eq_dephasedTargetState {d mL mR : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ}
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hC : IsChargedDualUnitary U PL PR)
    (L : ℕ) [NeZero L] (l x t : ℕ)
    (hlx : l ≤ x) (ht1 : x < 2 * t) (ht2 : 2 * t < x + 2 * l)
    (hL : 2 * l + x + 2 * t ≤ L) :
    let k := l - Int.natAbs ((2 * t : ℤ) - (x + l : ℤ))
    ∃ (e : (disjointIntervalCells L l x → Fin d × Fin d) ≃ StrippedConfig l d)
      (W : Matrix (disjointIntervalCells L l x → Fin d × Fin d)
        (disjointIntervalCells L l x → Fin d × Fin d) ℂ)
      (e_k : ((Fin l → Fin d) × (Fin l → Fin d)) ≃
        (Fin (2 * l - 2 * k) → Fin d) × (Fin k → Fin d × Fin d)),
      W ∈ Matrix.unitaryGroup (disjointIntervalCells L l x → Fin d × Fin d) ℂ ∧
      (Matrix.blockDephase (strippedChargeProj PL PR l)
          ((W * reducedDensityMatrix U L l x t * Wᴴ).submatrix e.symm e.symm)).submatrix
        (Equiv.prodCongr (Equiv.refl _) e_k.symm)
        (Equiv.prodCongr (Equiv.refl _) e_k.symm) =
        dephasedTargetState PL PR l k := by
  intro k
  obtain ⟨e, W, hW, hmain, _, _⟩ :=
    exists_intermediate_transfer_factorization hd hC.isDualUnitary L l x t hlx ht1 ht2 hL
  obtain ⟨e_k, he_k⟩ := bipartiteMap_dephase_coreTwoIntervalState hd hC hlx ht1 ht2
  refine ⟨e, W, e_k, hW, ?_⟩
  rw [hmain, blockDephase_strippedChargeProj_apply hd PL PR l,
    ← bipartiteMap_foldedDephase_eq_blockDephase hC.projLeft hC.projRight l,
    bipartiteMap_foldedDephase_transfer_pow hd hC l (min x (2 * t - l))]
  let I : Matrix ((Fin l → Fin d) × (Fin l → Fin d))
      ((Fin l → Fin d) × (Fin l → Fin d)) ℂ := 1
  have hsub :
      ((((d : ℝ) ^ (2 * l))⁻¹ • I) ⊗ₖ
        bipartiteMap (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PL)
          (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PR)
          (coreTwoIntervalState U l x t)).submatrix
        (Equiv.prodCongr (Equiv.refl _) e_k.symm)
        (Equiv.prodCongr (Equiv.refl _) e_k.symm) =
      (((d : ℝ) ^ (2 * l))⁻¹ • I) ⊗ₖ
        (bipartiteMap (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PL)
          (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PR)
          (coreTwoIntervalState U l x t)).submatrix e_k.symm e_k.symm := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [hsub, he_k, dephasedTargetState_def]

/-- **Charged dual-unitary entanglement entropy upper bound**: for a charged dual-unitary circuit
with complete left and right soliton projector sets `PL` and `PR` in the intermediate-time window
`x < 2 * t < x + 2 * l`, the two-interval entanglement entropy is bounded above by
`4 * l * log d - (l - |2 * t - (x + l)|) * bellChargeMutualInfo PL PR`. -/
theorem theorem2_charged_entanglement_bound {d mL mR : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ}
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hC : IsChargedDualUnitary U PL PR)
    (L : ℕ) [NeZero L] (l x t : ℕ)
    (hlx : l ≤ x) (ht1 : x < 2 * t) (ht2 : 2 * t < x + 2 * l)
    (hL : 2 * l + x + 2 * t ≤ L) :
    entanglementEntropy U L l x t ≤
      4 * (l : ℝ) * Real.log d -
        ((l - Int.natAbs ((2 * t : ℤ) - (x + l : ℤ)) : ℕ) : ℝ) *
          bellChargeMutualInfo PL PR := by
  set k := l - Int.natAbs ((2 * t : ℤ) - (x + l : ℤ))
  obtain ⟨e, W, e_k, hW, hdeph⟩ :=
    exists_stripped_blockDephase_eq_dephasedTargetState hd hC L l x t hlx ht1 ht2 hL
  have hWWh : Wᴴ * W = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
  have hρ_dm :=
    isDensityMatrix_reducedDensityMatrix hd hC.isDualUnitary.mem_unitaryGroup L l x t
  have hρ'_psd : ((W * reducedDensityMatrix U L l x t * Wᴴ).submatrix e.symm e.symm).PosSemidef :=
    (hρ_dm.posSemidef.mul_mul_conjTranspose_same W).submatrix e.symm
  have hS_eq : entanglementEntropy U L l x t =
      ((W * reducedDensityMatrix U L l x t * Wᴴ).submatrix e.symm e.symm).vonNeumannEntropy := by
    rw [entanglementEntropy_def, ← Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hWWh,
      ← Matrix.vonNeumannEntropy_submatrix_equiv e.symm]
  have hP := isCompleteOrthProjFamily_strippedChargeProj hC.projLeft hC.projRight l
  have hmono := hP.vonNeumannEntropy_le_blockDephase hρ'_psd
  have htarget :
      (Matrix.blockDephase (strippedChargeProj PL PR l)
          ((W * reducedDensityMatrix U L l x t * Wᴴ).submatrix e.symm e.symm)).vonNeumannEntropy =
        4 * (l : ℝ) * Real.log d - (k : ℝ) * bellChargeMutualInfo PL PR := by
    rw [← Matrix.vonNeumannEntropy_submatrix_equiv (Equiv.prodCongr (Equiv.refl _) e_k.symm),
      hdeph, vonNeumannEntropy_dephasedTargetState hd hC.projLeft hC.projRight (by omega : k ≤ l)]
  rw [hS_eq, ← htarget]
  exact hmono

/-- Under symmetric right-moving projectors (`(PR β)ᵀ = PR β`), the charged dual-unitary
entanglement upper bound holds with `chargeMutualInfo PL PR`. -/
theorem theorem2_charged_entanglement_bound_of_transpose_eq {d mL mR : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ}
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hC : IsChargedDualUnitary U PL PR)
    (hPR : ∀ β : Fin mR, (PR β)ᵀ = PR β)
    (L : ℕ) [NeZero L] (l x t : ℕ)
    (hlx : l ≤ x) (ht1 : x < 2 * t) (ht2 : 2 * t < x + 2 * l)
    (hL : 2 * l + x + 2 * t ≤ L) :
    entanglementEntropy U L l x t ≤
      4 * (l : ℝ) * Real.log d -
        ((l - Int.natAbs ((2 * t : ℤ) - (x + l : ℤ)) : ℕ) : ℝ) *
          chargeMutualInfo PL PR := by
  rw [← bellChargeMutualInfo_eq_chargeMutualInfo_of_transpose_eq hPR]
  exact theorem2_charged_entanglement_bound hd hC L l x t hlx ht1 ht2 hL

end Papers.arxiv_2408_16750
