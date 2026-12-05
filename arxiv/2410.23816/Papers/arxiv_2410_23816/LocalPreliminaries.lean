module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, Espen Sande, Annalisa Buffa,
   "A theoretical analysis of mass scaling techniques", arXiv:2410.23816 (v2),
   https://arxiv.org/abs/2410.23816. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23816.Defs

/-!
# Local Mass Scaling Preliminaries and Finite Element Assembly Bounds

Generalized eigenvalue perturbation inequalities, spectral condition number inequalities,
finite element assembly operators, and element-level spectral bounds (Fried's conditioning
inequalities and the Irons–Treharne / Wathen generalized eigenvalue bounds) for the
formalization of Voet, Sande, and Buffa, *A theoretical analysis of mass scaling techniques*
(`arXiv:2410.23816v2`). All results in this module are proved under standard Lean axioms.

## Main declarations

* `eig_bounds_first`, `eig_bounds_second`: multiplicative bounds for `λ_k(A, B)` via an
  intermediate SPD matrix `C`.
* `eig_pert_bounds_mass`: two-sided bounds on the eigenvalue ratio `λ_k(K, M) / λ_k(K, M̄)`.
* `conditioning_bound`: condition number inequality `κ(A) / κ(B) ≤ κ(A, B)`.
* `elemExtract`, `assembleMatrix`, `globalExtract`, `blockDiagElem`, `nodeMultiplicity`,
  `maxNodeMultiplicity`: finite element assembly operators and node multiplicity counts.
* `assembleMatrix_eq_globalExtract`, `dotProduct_assembleMatrix_mulVec`,
  `dotProduct_globalExtract_self`, `globalExtract_norm_sq_const`: algebraic and quadratic-form
  identities for assembled matrices.
* `assembleMatrix_quadForm_bounds`, `conditioning_FEM_matrices_max_le`,
  `conditioning_FEM_matrices_le_pmax_mul`, `conditioning_FEM_matrices_min_le`, `upper_cond_M`:
  Fried's element-level eigenvalue and condition number bounds for assembled matrices.
* `bounds_generalized_eig_min`, `bounds_generalized_eig_max`: Irons–Treharne / Wathen bounds
  on the extreme generalized eigenvalues of assembled matrix pairs.
* `local_eigenfreq_ratio_bounds`, `local_cond_ratio_bound`: combined element-to-global
  eigenfrequency ratio and condition number bounds for local mass scaling.

## Source correspondence

Corresponds to Section 2.2.1 (`th: eig_bounds`, `eq: ineq1`, `eq: ineq2`,
`eq: eig_pert_bounds_mass`, `cor: conditioning_bound`, `eq: assembly`,
`lem: conditioning_FEM_matrices`, `eq: upper_cond_M`, `th: bounds_generalized_eig`) and the
constant-vector extraction norm identity in Section 3.1 of `arXiv:2410.23816v2`
(`main.tex`).

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Matrix
open scoped Pointwise

namespace Papers.arxiv_2410_23816

/-! ### Multiplicative Generalized Eigenvalue Bounds and Conditioning Inequality -/

section EigBounds

private theorem subspaceSupNonZero_const_mul {ι : Type*} {c : ℝ} (hc : 0 ≤ c)
    (f : (ι → ℝ) → ℝ) (F : Submodule ℝ (ι → ℝ)) :
    subspaceSupNonZero (fun x ↦ c * f x) F = c * subspaceSupNonZero f F := by
  rw [subspaceSupNonZero_def, subspaceSupNonZero_def]
  have hset : {r : ℝ | ∃ x ∈ F, x ≠ 0 ∧ c * f x = r} =
      c • {r : ℝ | ∃ x ∈ F, x ≠ 0 ∧ f x = r} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨x, hxF, hx0, rfl⟩
      exact ⟨f x, ⟨x, hxF, hx0, rfl⟩, rfl⟩
    · rintro ⟨a, ⟨x, hxF, hx0, rfl⟩, rfl⟩
      exact ⟨x, hxF, hx0, rfl⟩
  rw [hset, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

private theorem minMaxFunctional_const_mul {ι : Type*} {c : ℝ} (hc : 0 ≤ c)
    (f : (ι → ℝ) → ℝ) (m : ℕ) :
    minMaxFunctional (fun x ↦ c * f x) m = c * minMaxFunctional f m := by
  rw [minMaxFunctional_def, minMaxFunctional_def]
  have hset : {r : ℝ | ∃ F : Submodule ℝ (ι → ℝ),
        Module.finrank ℝ F = m ∧ subspaceSupNonZero (fun x ↦ c * f x) F = r} =
      c • {r : ℝ | ∃ F : Submodule ℝ (ι → ℝ),
        Module.finrank ℝ F = m ∧ subspaceSupNonZero f F = r} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨F, hF, rfl⟩
      exact ⟨subspaceSupNonZero f F, ⟨F, hF, rfl⟩, (subspaceSupNonZero_const_mul hc f F).symm⟩
    · rintro ⟨a, ⟨F, hF, rfl⟩, rfl⟩
      exact ⟨F, hF, subspaceSupNonZero_const_mul hc f F⟩
  rw [hset, Real.sInf_smul_of_nonneg hc, smul_eq_mul]

private theorem genRayleighQuotient_mul_chain {ι : Type*} [Fintype ι]
    {A B C : Matrix ι ι ℝ} (hC : C.PosDef) {x : ι → ℝ} (hx : x ≠ 0) :
    genRayleighQuotient A B x = genRayleighQuotient A C x * genRayleighQuotient C B x := by
  rw [genRayleighQuotient_def, genRayleighQuotient_def, genRayleighQuotient_def]
  have hCx : x ⬝ᵥ C *ᵥ x ≠ 0 := ne_of_gt (by simpa using hC.dotProduct_mulVec_pos hx)
  exact (div_mul_div_cancel₀ hCx).symm

private theorem bddBelow_const_mul_genRayleigh {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosDef) {c : ℝ} (hc : 0 ≤ c) :
    BddBelow {r : ℝ | ∃ x ∈ (⊤ : Submodule ℝ (ι → ℝ)), x ≠ 0 ∧
      c * genRayleighQuotient A B x = r} := by
  refine ⟨0, ?_⟩
  rintro r ⟨x, _, _, rfl⟩
  exact mul_nonneg hc (genRayleighQuotient_nonneg hA hB x)

private theorem bddAbove_const_mul_genRayleigh {ι : Type*} [Fintype ι]
    [Nonempty ι] {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.PosDef) {c : ℝ} (hc : 0 ≤ c) :
    BddAbove {r : ℝ | ∃ x ∈ (⊤ : Submodule ℝ (ι → ℝ)), x ≠ 0 ∧
      c * genRayleighQuotient A B x = r} := by
  classical
  refine ⟨c * genEigenvalues hA hB
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩, ?_⟩
  rintro r ⟨x, _, hx0, rfl⟩
  exact mul_le_mul_of_nonneg_left (genRayleighQuotient_le_genEigenvalues_last hA hB hx0) hc

/-- First multiplicative inequality for generalized eigenvalues: for `A` positive semidefinite
and `B, C` positive definite, `λ_k(A, C) λ_1(C, B) ≤ λ_k(A, B) ≤ λ_k(A, C) λ_n(C, B)`. -/
theorem eig_bounds_first {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B C : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosDef) (hC : C.PosDef)
    (k : Fin (Fintype.card ι)) :
    genEigenvalues hA.isHermitian hC k *
        genEigenvalues hC.isHermitian hB ⟨0, Fintype.card_pos⟩ ≤
      genEigenvalues hA.isHermitian hB k ∧
    genEigenvalues hA.isHermitian hB k ≤
      genEigenvalues hA.isHermitian hC k *
        genEigenvalues hC.isHermitian hB
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  set c₁ := genEigenvalues hC.isHermitian hB ⟨0, Fintype.card_pos⟩
  set cₙ := genEigenvalues hC.isHermitian hB
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hc₁ : 0 ≤ c₁ := genEigenvalues_nonneg hC.posSemidef hB _
  have hcₙ : 0 ≤ cₙ := genEigenvalues_nonneg hC.posSemidef hB _
  have hfin : k.1 + 1 ≤ Module.finrank ℝ (⊤ : Submodule ℝ (ι → ℝ)) := by
    rw [finrank_top, Module.finrank_pi]
    exact k.isLt
  constructor
  · rw [mul_comm, genEigenvalues_eq_minMaxFunctional, genEigenvalues_eq_minMaxFunctional,
      ← minMaxFunctional_const_mul hc₁, ← Matrix.minMaxSubspaceFunctional_top,
      ← Matrix.minMaxSubspaceFunctional_top]
    refine Matrix.minMaxSubspaceFunctional_mono ⊤ (Nat.succ_pos _) hfin ?_
      (bddBelow_const_mul_genRayleigh hA hC hc₁) (bddAbove_genRayleighQuotient hA.isHermitian hB ⊤)
    intro x _ hx0
    rw [genRayleighQuotient_mul_chain (A := A) (B := B) hC hx0, mul_comm c₁]
    exact mul_le_mul_of_nonneg_left
      (genEigenvalues_zero_le_genRayleighQuotient hC.isHermitian hB hx0)
      (genRayleighQuotient_nonneg hA hC x)
  · rw [mul_comm, genEigenvalues_eq_minMaxFunctional, genEigenvalues_eq_minMaxFunctional,
      ← minMaxFunctional_const_mul hcₙ, ← Matrix.minMaxSubspaceFunctional_top,
      ← Matrix.minMaxSubspaceFunctional_top]
    refine Matrix.minMaxSubspaceFunctional_mono ⊤ (Nat.succ_pos _) hfin ?_
      (bddBelow_genRayleighQuotient hA.isHermitian hB ⊤)
      (bddAbove_const_mul_genRayleigh hA.isHermitian hC hcₙ)
    intro x _ hx0
    rw [genRayleighQuotient_mul_chain (A := A) (B := B) hC hx0, mul_comm cₙ]
    exact mul_le_mul_of_nonneg_left
      (genRayleighQuotient_le_genEigenvalues_last hC.isHermitian hB hx0)
      (genRayleighQuotient_nonneg hA hC x)

/-- Second multiplicative inequality for generalized eigenvalues: for `A` positive semidefinite
and `B, C` positive definite, `λ_1(A, C) λ_k(C, B) ≤ λ_k(A, B) ≤ λ_n(A, C) λ_k(C, B)`. -/
theorem eig_bounds_second {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B C : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosDef) (hC : C.PosDef)
    (k : Fin (Fintype.card ι)) :
    genEigenvalues hA.isHermitian hC ⟨0, Fintype.card_pos⟩ *
        genEigenvalues hC.isHermitian hB k ≤
      genEigenvalues hA.isHermitian hB k ∧
    genEigenvalues hA.isHermitian hB k ≤
      genEigenvalues hA.isHermitian hC
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
      genEigenvalues hC.isHermitian hB k := by
  set c₁ := genEigenvalues hA.isHermitian hC ⟨0, Fintype.card_pos⟩
  set cₙ := genEigenvalues hA.isHermitian hC
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hc₁ : 0 ≤ c₁ := genEigenvalues_nonneg hA hC _
  have hcₙ : 0 ≤ cₙ := genEigenvalues_nonneg hA hC _
  have hfin : k.1 + 1 ≤ Module.finrank ℝ (⊤ : Submodule ℝ (ι → ℝ)) := by
    rw [finrank_top, Module.finrank_pi]
    exact k.isLt
  constructor
  · rw [genEigenvalues_eq_minMaxFunctional, genEigenvalues_eq_minMaxFunctional,
      ← minMaxFunctional_const_mul hc₁, ← Matrix.minMaxSubspaceFunctional_top,
      ← Matrix.minMaxSubspaceFunctional_top]
    refine Matrix.minMaxSubspaceFunctional_mono ⊤ (Nat.succ_pos _) hfin ?_
      (bddBelow_const_mul_genRayleigh hC.posSemidef hB hc₁)
      (bddAbove_genRayleighQuotient hA.isHermitian hB ⊤)
    intro x _ hx0
    rw [genRayleighQuotient_mul_chain (A := A) (B := B) hC hx0]
    exact mul_le_mul_of_nonneg_right
      (genEigenvalues_zero_le_genRayleighQuotient hA.isHermitian hC hx0)
      (genRayleighQuotient_nonneg hC.posSemidef hB x)
  · rw [genEigenvalues_eq_minMaxFunctional, genEigenvalues_eq_minMaxFunctional,
      ← minMaxFunctional_const_mul hcₙ, ← Matrix.minMaxSubspaceFunctional_top,
      ← Matrix.minMaxSubspaceFunctional_top]
    refine Matrix.minMaxSubspaceFunctional_mono ⊤ (Nat.succ_pos _) hfin ?_
      (bddBelow_genRayleighQuotient hA.isHermitian hB ⊤)
      (bddAbove_const_mul_genRayleigh hC.isHermitian hB hcₙ)
    intro x _ hx0
    rw [genRayleighQuotient_mul_chain (A := A) (B := B) hC hx0]
    exact mul_le_mul_of_nonneg_right
      (genRayleighQuotient_le_genEigenvalues_last hA.isHermitian hC hx0)
      (genRayleighQuotient_nonneg hC.posSemidef hB x)

/-- Mass-perturbation eigenvalue ratio bounds: for SPD matrices `K, M, M̄`,
`λ_1(M̄, M) ≤ λ_k(K, M) / λ_k(K, M̄) ≤ λ_n(M̄, M)`. -/
theorem eig_pert_bounds_mass {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {K M Mbar : Matrix ι ι ℝ} (hK : K.PosDef) (hM : M.PosDef) (hMbar : Mbar.PosDef)
    (k : Fin (Fintype.card ι)) :
    genEigenvalues hMbar.isHermitian hM ⟨0, Fintype.card_pos⟩ ≤
      genEigenvalues hK.isHermitian hM k / genEigenvalues hK.isHermitian hMbar k ∧
    genEigenvalues hK.isHermitian hM k / genEigenvalues hK.isHermitian hMbar k ≤
      genEigenvalues hMbar.isHermitian hM
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hpos : 0 < genEigenvalues hK.isHermitian hMbar k := genEigenvalues_pos hK hMbar k
  obtain ⟨hlo, hhi⟩ := eig_bounds_first hK.posSemidef hM hMbar k
  exact ⟨(le_div_iff₀ hpos).mpr (by rwa [mul_comm]), (div_le_iff₀ hpos).mpr (by rwa [mul_comm])⟩

/-- Spectral condition number inequality: for SPD matrices `A` and `B`,
`κ(A) / κ(B) ≤ κ(A, B)`. -/
theorem conditioning_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    condNum hA / condNum hB ≤ genCondNum hA hB := by
  set k₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  set kₙ : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have h0 := (eig_bounds_first hA.posSemidef hB Matrix.PosDef.one k₀).2
  have hn := (eig_bounds_first hA.posSemidef hB Matrix.PosDef.one kₙ).1
  rw [genEigenvalues_one_right, genEigenvalues_one_left_last, ← div_eq_mul_inv] at h0
  rw [genEigenvalues_one_right, genEigenvalues_one_left_zero, ← div_eq_mul_inv] at hn
  have hAB0 : 0 < genEigenvalues hA.isHermitian hB k₀ := genEigenvalues_pos hA hB k₀
  rw [condNum_def, condNum_def, genCondNum_def, div_div_div_comm]
  exact div_le_div₀ (le_of_lt (genEigenvalues_pos hA hB kₙ)) hn hAB0 h0

end EigBounds

/-! ### Finite Element Assembly Operators and Identities -/

section Assembly

/-- Boolean element extraction matrix `L_e` mapping global node values to local element values
along an injective connectivity map `φₑ : ιₑ ↪ ι`. -/
def elemExtract {ιₑ ι : Type*} [DecidableEq ι] (φₑ : ιₑ ↪ ι) : Matrix ιₑ ι ℝ :=
  Matrix.of (fun k j ↦ if φₑ k = j then 1 else 0)

theorem elemExtract_def {ιₑ ι : Type*} [DecidableEq ι] (φₑ : ιₑ ↪ ι) :
    elemExtract φₑ = Matrix.of (fun k j ↦ if φₑ k = j then 1 else 0) := by
  rfl

@[simp]
theorem elemExtract_apply {ιₑ ι : Type*} [DecidableEq ι] (φₑ : ιₑ ↪ ι) (k : ιₑ) (j : ι) :
    elemExtract φₑ k j = if φₑ k = j then 1 else 0 := by
  rfl

/-- Applying `elemExtract φₑ` to a global vector `x` extracts the element subvector `x ∘ φₑ`. -/
theorem elemExtract_mulVec {ιₑ ι : Type*} [Fintype ι] [DecidableEq ι]
    (φₑ : ιₑ ↪ ι) (x : ι → ℝ) :
    elemExtract φₑ *ᵥ x = x ∘ φₑ := by
  ext k
  simp [Matrix.mulVec, dotProduct]

/-- The rows of `elemExtract φₑ` are orthonormal: `L_e L_eᵀ = I`. -/
theorem elemExtract_mul_transpose {ιₑ ι : Type*} [Fintype ι] [DecidableEq ιₑ] [DecidableEq ι]
    (φₑ : ιₑ ↪ ι) :
    elemExtract φₑ * (elemExtract φₑ)ᵀ = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, elemExtract_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (φₑ a)]
  · by_cases hab : a = b
    · subst hab; simp
    · have hne : φₑ b ≠ φₑ a := fun h ↦ hab (φₑ.injective h.symm)
      simp [hab, hne]
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Finite element assembly `A = ∑ e, L_eᵀ A_e L_e`. -/
def assembleMatrix {E ιₑ ι : Type*} [Fintype E] [Fintype ιₑ] [DecidableEq ι]
    (φ : E → (ιₑ ↪ ι)) (Ae : E → Matrix ιₑ ιₑ ℝ) : Matrix ι ι ℝ :=
  ∑ e : E, (elemExtract (φ e))ᵀ * Ae e * elemExtract (φ e)

theorem assembleMatrix_def {E ιₑ ι : Type*} [Fintype E] [Fintype ιₑ] [DecidableEq ι]
    (φ : E → (ιₑ ↪ ι)) (Ae : E → Matrix ιₑ ιₑ ℝ) :
    assembleMatrix φ Ae = ∑ e : E, (elemExtract (φ e))ᵀ * Ae e * elemExtract (φ e) := by
  rfl

/-- Stacked global element extraction matrix `L` whose block rows are `L_e`. -/
def globalExtract {E ιₑ ι : Type*} [DecidableEq ι] (φ : E → (ιₑ ↪ ι)) :
    Matrix (E × ιₑ) ι ℝ :=
  Matrix.of (fun p j ↦ elemExtract (φ p.1) p.2 j)

theorem globalExtract_def {E ιₑ ι : Type*} [DecidableEq ι] (φ : E → (ιₑ ↪ ι)) :
    globalExtract φ = Matrix.of (fun p j ↦ elemExtract (φ p.1) p.2 j) := by
  rfl

@[simp]
theorem globalExtract_apply {E ιₑ ι : Type*} [DecidableEq ι] (φ : E → (ιₑ ↪ ι))
    (p : E × ιₑ) (j : ι) :
    globalExtract φ p j = elemExtract (φ p.1) p.2 j := by
  rfl

/-- Applying `globalExtract φ` to `x` yields the stacked element subvectors. -/
theorem globalExtract_mulVec {E ιₑ ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : E → (ιₑ ↪ ι)) (x : ι → ℝ) (p : E × ιₑ) :
    (globalExtract φ *ᵥ x) p = x (φ p.1 p.2) := by
  simp [Matrix.mulVec, dotProduct]

/-- Block-diagonal unassembled element matrix `diag(A_1, ..., A_N)`. -/
def blockDiagElem {E ιₑ : Type*} [DecidableEq E] (Ae : E → Matrix ιₑ ιₑ ℝ) :
    Matrix (E × ιₑ) (E × ιₑ) ℝ :=
  Matrix.of (fun p q ↦ if p.1 = q.1 then Ae p.1 p.2 q.2 else 0)

theorem blockDiagElem_def {E ιₑ : Type*} [DecidableEq E] (Ae : E → Matrix ιₑ ιₑ ℝ) :
    blockDiagElem Ae = Matrix.of (fun p q ↦ if p.1 = q.1 then Ae p.1 p.2 q.2 else 0) := by
  rfl

@[simp]
theorem blockDiagElem_apply {E ιₑ : Type*} [DecidableEq E] (Ae : E → Matrix ιₑ ιₑ ℝ)
    (p q : E × ιₑ) :
    blockDiagElem Ae p q = if p.1 = q.1 then Ae p.1 p.2 q.2 else 0 := by
  rfl

/-- Compact assembly factorization `A = Lᵀ diag(A_e) L`. -/
theorem assembleMatrix_eq_globalExtract {E ιₑ ι : Type*} [Fintype E] [DecidableEq E]
    [Fintype ιₑ] [DecidableEq ι] (φ : E → (ιₑ ↪ ι)) (Ae : E → Matrix ιₑ ιₑ ℝ) :
    assembleMatrix φ Ae = (globalExtract φ)ᵀ * blockDiagElem Ae * globalExtract φ := by
  ext i j
  rw [assembleMatrix_def]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, globalExtract_apply,
    blockDiagElem_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single e]
  · simp
  · intro e' _ he'; simp [he']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Number of elements `p_i` connected to global node `i`. -/
def nodeMultiplicity {E ιₑ ι : Type*} [Fintype E] [Fintype ιₑ] [DecidableEq ι]
    (φ : E → (ιₑ ↪ ι)) (i : ι) : ℕ :=
  (Finset.univ.filter (fun e : E ↦ ∃ k : ιₑ, φ e k = i)).card

theorem nodeMultiplicity_def {E ιₑ ι : Type*} [Fintype E] [Fintype ιₑ] [DecidableEq ι]
    (φ : E → (ιₑ ↪ ι)) (i : ι) :
    nodeMultiplicity φ i = (Finset.univ.filter (fun e : E ↦ ∃ k : ιₑ, φ e k = i)).card := by
  rfl

/-- Maximum number of elements `p_max` connected to any global node. -/
def maxNodeMultiplicity {E ιₑ ι : Type*} [Fintype E] [Fintype ιₑ] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (φ : E → (ιₑ ↪ ι)) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (nodeMultiplicity φ)

theorem maxNodeMultiplicity_def {E ιₑ ι : Type*} [Fintype E] [Fintype ιₑ] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (φ : E → (ιₑ ↪ ι)) :
    maxNodeMultiplicity φ = Finset.univ.sup' Finset.univ_nonempty (nodeMultiplicity φ) := by
  rfl

/-- Quadratic form of an assembled matrix splits as the sum of local element quadratic forms. -/
theorem dotProduct_assembleMatrix_mulVec {E ιₑ ι : Type*} [Fintype E] [Fintype ιₑ]
    [Fintype ι] [DecidableEq ι] (φ : E → (ιₑ ↪ ι)) (Ae : E → Matrix ιₑ ιₑ ℝ) (x : ι → ℝ) :
    x ⬝ᵥ assembleMatrix φ Ae *ᵥ x = ∑ e : E, (x ∘ φ e) ⬝ᵥ Ae e *ᵥ (x ∘ φ e) := by
  rw [assembleMatrix_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, elemExtract_mulVec]

/-- Squared Euclidean norm of `L x` equals the node-multiplicity weighted sum of squared entries.
-/
theorem dotProduct_globalExtract_self {E ιₑ ι : Type*} [Fintype E] [Fintype ιₑ]
    [Fintype ι] [DecidableEq ι] (φ : E → (ιₑ ↪ ι)) (x : ι → ℝ) :
    (globalExtract φ *ᵥ x) ⬝ᵥ (globalExtract φ *ᵥ x) =
      ∑ i : ι, (nodeMultiplicity φ i : ℝ) * (x i) ^ 2 := by
  have h1 : (globalExtract φ *ᵥ x) ⬝ᵥ (globalExtract φ *ᵥ x) =
      ∑ e : E, ∑ k : ιₑ, (x (φ e k)) ^ 2 := by
    simp only [dotProduct, globalExtract_mulVec, Fintype.sum_prod_type, sq]
  rw [h1]
  have h2 : ∀ (e : E) (k : ιₑ),
      (x (φ e k)) ^ 2 = ∑ i : ι, if φ e k = i then (x i) ^ 2 else 0 := by
    intro e k
    rw [Finset.sum_eq_single (φ e k)]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h2]
  calc ∑ e : E, ∑ k : ιₑ, ∑ i : ι, (if φ e k = i then (x i) ^ 2 else 0)
      = ∑ e : E, ∑ i : ι, ∑ k : ιₑ, (if φ e k = i then (x i) ^ 2 else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : ι, ∑ e : E, ∑ k : ιₑ, (if φ e k = i then (x i) ^ 2 else 0) := Finset.sum_comm
    _ = ∑ i : ι, (nodeMultiplicity φ i : ℝ) * (x i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [nodeMultiplicity_def, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases h : ∃ k : ιₑ, φ e k = i
        · rcases h with ⟨k₀, hk₀⟩
          have hex : ∃ k : ιₑ, φ e k = i := ⟨k₀, hk₀⟩
          rw [Finset.sum_eq_single k₀]
          · simp [hk₀, hex]
          · intro k _ hk
            have hne : φ e k ≠ i := fun h' ↦ hk ((φ e).injective (h'.trans hk₀.symm))
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · have hall : ∀ k : ιₑ, φ e k ≠ i := not_exists.mp h
          simp [hall]

/-- Every node covered by at least one element has multiplicity at least `1`. -/
theorem one_le_nodeMultiplicity {E ιₑ ι : Type*} [Fintype E] [Fintype ιₑ] [DecidableEq ι]
    (φ : E → (ιₑ ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i) (i : ι) :
    1 ≤ nodeMultiplicity φ i := by
  rw [nodeMultiplicity_def]
  rcases hcov i with ⟨e, k, hk⟩
  exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk⟩⟩

/-- Every node multiplicity is bounded above by `maxNodeMultiplicity`. -/
theorem nodeMultiplicity_le_maxNodeMultiplicity {E ιₑ ι : Type*} [Fintype E] [Fintype ιₑ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (φ : E → (ιₑ ↪ ι)) (i : ι) :
    nodeMultiplicity φ i ≤ maxNodeMultiplicity φ := by
  rw [maxNodeMultiplicity_def]
  exact Finset.le_sup' (nodeMultiplicity φ) (Finset.mem_univ i)

/-- If every global node belongs to at least one element, then `1 ≤ maxNodeMultiplicity φ`. -/
theorem one_le_maxNodeMultiplicity {E ιₑ ι : Type*} [Fintype E] [Fintype ιₑ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (φ : E → (ιₑ ↪ ι))
    (hcov : ∀ i : ι, ∃ e k, φ e k = i) :
    1 ≤ maxNodeMultiplicity φ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact le_trans (one_le_nodeMultiplicity φ hcov i₀)
    (nodeMultiplicity_le_maxNodeMultiplicity φ i₀)

/-- Assembly preserves symmetry (`IsHermitian`). -/
theorem assembleMatrix_isHermitian {E ιₑ ι : Type*} [Fintype E] [Fintype ιₑ] [DecidableEq ι]
    (φ : E → (ιₑ ↪ ι)) {Ae : E → Matrix ιₑ ιₑ ℝ} (hAe : ∀ e, (Ae e).IsHermitian) :
    (assembleMatrix φ Ae).IsHermitian := by
  rw [assembleMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have he : (Ae e)ᵀ = Ae e := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (hAe e).eq
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, he,
    Matrix.mul_assoc]

/-- Assembly of positive semidefinite element matrices is positive semidefinite. -/
theorem assembleMatrix_posSemidef {E ιₑ ι : Type*} [Fintype E] [Fintype ιₑ] [Finite ι]
    [DecidableEq ι] (φ : E → (ιₑ ↪ ι)) {Ae : E → Matrix ιₑ ιₑ ℝ}
    (hAe : ∀ e, (Ae e).PosSemidef) :
    (assembleMatrix φ Ae).PosSemidef := by
  have _ : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨assembleMatrix_isHermitian φ (fun e ↦ (hAe e).isHermitian), fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct_assembleMatrix_mulVec]
  exact Finset.sum_nonneg fun e _ ↦ by simpa using (hAe e).dotProduct_mulVec_nonneg (x ∘ φ e)

/-- Assembly of positive definite element matrices over a covering mesh is positive definite. -/
theorem assembleMatrix_posDef {E ιₑ ι : Type*} [Fintype E] [Fintype ιₑ] [Finite ι]
    [DecidableEq ι] (φ : E → (ιₑ ↪ ι)) {Ae : E → Matrix ιₑ ιₑ ℝ}
    (hAe : ∀ e, (Ae e).PosDef) (hcov : ∀ i : ι, ∃ e k, φ e k = i) :
    (assembleMatrix φ Ae).PosDef := by
  have _ : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨assembleMatrix_isHermitian φ (fun e ↦ (hAe e).isHermitian), fun x hx ↦ ?_⟩
  simp only [star_trivial, dotProduct_assembleMatrix_mulVec]
  have hex_i : ∃ i : ι, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  rcases hex_i with ⟨i, hi⟩
  rcases hcov i with ⟨e₀, k₀, hk₀⟩
  have hxe₀ : x ∘ φ e₀ ≠ 0 := by
    intro h0
    have := congrFun h0 k₀
    simp only [Function.comp_apply, hk₀, Pi.zero_apply] at this
    exact hi this
  refine Finset.sum_pos' (fun e _ ↦ ?_) ⟨e₀, Finset.mem_univ _, ?_⟩
  · simpa using (hAe e).posSemidef.dotProduct_mulVec_nonneg (x ∘ φ e)
  · simpa using (hAe e₀).dotProduct_mulVec_pos hxe₀

/-- Exact squared Euclidean norm of `L x₁` for the normalized constant vector
`x₁ = (1 / √n) 1`: `‖L x₁‖₂² = (m N) / n`. -/
theorem globalExtract_norm_sq_const {E ιₑ ι : Type*} [Fintype E] [Fintype ιₑ]
    [Fintype ι] [DecidableEq ι] (φ : E → (ιₑ ↪ ι)) :
    (globalExtract φ *ᵥ fun _ : ι ↦ 1 / Real.sqrt (Fintype.card ι)) ⬝ᵥ
        (globalExtract φ *ᵥ fun _ : ι ↦ 1 / Real.sqrt (Fintype.card ι)) =
      (Fintype.card ιₑ * Fintype.card E : ℝ) / (Fintype.card ι : ℝ) := by
  have hn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  simp only [dotProduct, globalExtract_mulVec, Fintype.sum_prod_type]
  have hterm : (1 / Real.sqrt (Fintype.card ι)) * (1 / Real.sqrt (Fintype.card ι)) =
      1 / (Fintype.card ι : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt hn]
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Assembly

/-! ### Fried's Finite Element Conditioning Bounds -/

section FriedBounds

/-- Quadratic-form sandwich for an assembled matrix in terms of extreme element eigenvalues and
`‖L x‖₂²`. -/
theorem assembleMatrix_quadForm_bounds {E ιₑ ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ιₑ] [DecidableEq ιₑ] [Nonempty ιₑ] [Fintype ι] [DecidableEq ι]
    (φ : E → (ιₑ ↪ ι)) {Ae : E → Matrix ιₑ ιₑ ℝ} (hAe : ∀ e, (Ae e).IsHermitian) (x : ι → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty
          (fun e ↦ (hAe e).eigenvaluesInc ⟨0, Fintype.card_pos⟩) *
        ((globalExtract φ *ᵥ x) ⬝ᵥ (globalExtract φ *ᵥ x)) ≤
      x ⬝ᵥ assembleMatrix φ Ae *ᵥ x ∧
    x ⬝ᵥ assembleMatrix φ Ae *ᵥ x ≤
      Finset.univ.sup' Finset.univ_nonempty
          (fun e ↦ (hAe e).eigenvaluesInc
            ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) *
        ((globalExtract φ *ᵥ x) ⬝ᵥ (globalExtract φ *ᵥ x)) := by
  set lamMin := Finset.univ.inf' Finset.univ_nonempty
    (fun e ↦ (hAe e).eigenvaluesInc ⟨0, Fintype.card_pos⟩)
  set lamMax := Finset.univ.sup' Finset.univ_nonempty
    (fun e ↦ (hAe e).eigenvaluesInc
      ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
  have hnorm : (globalExtract φ *ᵥ x) ⬝ᵥ (globalExtract φ *ᵥ x) =
      ∑ e : E, (x ∘ φ e) ⬝ᵥ (x ∘ φ e) := by
    simp only [dotProduct, globalExtract_mulVec, Fintype.sum_prod_type, Function.comp_apply]
  rw [dotProduct_assembleMatrix_mulVec, hnorm, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun e _ ↦ ?_
    by_cases hxe : x ∘ φ e = 0
    · simp [hxe]
    · have hle : lamMin ≤ rayleighQuotient (Ae e) (x ∘ φ e) :=
        le_trans (Finset.inf'_le _ (Finset.mem_univ e))
          ((hAe e).eigenvaluesInc_zero_le_rayleighQuotient hxe)
      exact (Matrix.le_rayleighQuotient_iff hxe).mp hle
  · refine Finset.sum_le_sum fun e _ ↦ ?_
    by_cases hxe : x ∘ φ e = 0
    · simp [hxe]
    · have hle : rayleighQuotient (Ae e) (x ∘ φ e) ≤ lamMax :=
        le_trans ((hAe e).rayleighQuotient_le_eigenvaluesInc_last hxe)
          (Finset.le_sup' (fun e ↦ (hAe e).eigenvaluesInc
            ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) (Finset.mem_univ e))
      exact (Matrix.rayleighQuotient_le_iff hxe).mp hle

/-- Lower bound on the largest eigenvalue of an assembled SPSD matrix:
`max_e λ_m(A_e) ≤ λ_n(A)`. -/
theorem conditioning_FEM_matrices_max_le {E ιₑ ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ιₑ] [DecidableEq ιₑ] [Nonempty ιₑ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : E → (ιₑ ↪ ι)) {Ae : E → Matrix ιₑ ιₑ ℝ} (hAe : ∀ e, (Ae e).PosSemidef) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun e ↦ (hAe e).isHermitian.eigenvaluesInc
          ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ≤
      (assembleMatrix_posSemidef φ hAe).isHermitian.eigenvaluesInc
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [Finset.sup'_le_iff]
  intro l _
  set km : Fin (Fintype.card ιₑ) :=
    ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  obtain ⟨u, hu⟩ := exists_isGenEigenpair_genEigenvalues
    (hAe l).isHermitian Matrix.PosDef.one km
  obtain ⟨hu0, hueq⟩ := (isGenEigenpair_iff _ _ _ _).mp hu
  rw [genEigenvalues_one_right, one_mulVec] at hueq
  let x : ι → ℝ := (elemExtract (φ l))ᵀ *ᵥ u
  have hxl : x ∘ φ l = u := by
    rw [← elemExtract_mulVec, Matrix.mulVec_mulVec, elemExtract_mul_transpose, one_mulVec]
  have hxx : x ⬝ᵥ x = u ⬝ᵥ u := by
    calc x ⬝ᵥ x
        = ((elemExtract (φ l))ᵀ *ᵥ u) ⬝ᵥ ((elemExtract (φ l))ᵀ *ᵥ u) := rfl
      _ = (u ᵥ* elemExtract (φ l)) ⬝ᵥ ((elemExtract (φ l))ᵀ *ᵥ u) := by
            rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
      _ = u ⬝ᵥ (elemExtract (φ l) *ᵥ ((elemExtract (φ l))ᵀ *ᵥ u)) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
      _ = u ⬝ᵥ u := by
            rw [Matrix.mulVec_mulVec, elemExtract_mul_transpose, one_mulVec]
  have hx0 : x ≠ 0 := by
    intro h0
    have hdot : u ⬝ᵥ u = 0 := by rw [← hxx, h0, dotProduct_zero]
    exact hu0 (dotProduct_self_eq_zero.mp hdot)
  have hquad : (hAe l).isHermitian.eigenvaluesInc km * (x ⬝ᵥ x) ≤
      x ⬝ᵥ assembleMatrix φ Ae *ᵥ x := by
    rw [dotProduct_assembleMatrix_mulVec]
    have hsingle : (x ∘ φ l) ⬝ᵥ Ae l *ᵥ (x ∘ φ l) ≤
        ∑ e : E, (x ∘ φ e) ⬝ᵥ Ae e *ᵥ (x ∘ φ e) :=
      Finset.single_le_sum
        (fun e _ ↦ by simpa using (hAe e).dotProduct_mulVec_nonneg (x ∘ φ e))
        (Finset.mem_univ l)
    refine le_trans ?_ hsingle
    rw [hxl, hueq, dotProduct_smul, smul_eq_mul, hxx]
  exact le_trans ((Matrix.le_rayleighQuotient_iff hx0).mpr hquad)
    ((assembleMatrix_posSemidef φ hAe).isHermitian.rayleighQuotient_le_eigenvaluesInc_last hx0)

/-- Upper bound on the largest eigenvalue of an assembled SPSD matrix:
`λ_n(A) ≤ p_max * max_e λ_m(A_e)`. -/
theorem conditioning_FEM_matrices_le_pmax_mul {E ιₑ ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ιₑ] [DecidableEq ιₑ] [Nonempty ιₑ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : E → (ιₑ ↪ ι)) {Ae : E → Matrix ιₑ ιₑ ℝ} (hAe : ∀ e, (Ae e).PosSemidef) :
    (assembleMatrix_posSemidef φ hAe).isHermitian.eigenvaluesInc
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      (maxNodeMultiplicity φ : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty
          (fun e ↦ (hAe e).isHermitian.eigenvaluesInc
            ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  set lamMax := Finset.univ.sup' Finset.univ_nonempty
    (fun e ↦ (hAe e).isHermitian.eigenvaluesInc
      ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
  have hlamMax_nonneg : 0 ≤ lamMax := by
    obtain ⟨e₀⟩ := ‹Nonempty E›
    exact le_trans ((hAe e₀).eigenvaluesInc_nonneg _)
      (Finset.le_sup' (fun e ↦ (hAe e).isHermitian.eigenvaluesInc
        ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) (Finset.mem_univ e₀))
  rw [← genEigenvalues_one_right]
  refine genEigenvalues_last_le_of_forall_le
    (assembleMatrix_posSemidef φ hAe).isHermitian Matrix.PosDef.one fun x hx0 ↦ ?_
  rw [genRayleighQuotient_one_right, Matrix.rayleighQuotient_le_iff hx0]
  have hq := (assembleMatrix_quadForm_bounds φ (fun e ↦ (hAe e).isHermitian) x).2
  have hLx : (globalExtract φ *ᵥ x) ⬝ᵥ (globalExtract φ *ᵥ x) ≤
      (maxNodeMultiplicity φ : ℝ) * (x ⬝ᵥ x) := by
    rw [dotProduct_globalExtract_self, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (nodeMultiplicity_le_maxNodeMultiplicity φ i)) (mul_self_nonneg (x i))
  calc x ⬝ᵥ assembleMatrix φ Ae *ᵥ x
      ≤ lamMax * ((globalExtract φ *ᵥ x) ⬝ᵥ (globalExtract φ *ᵥ x)) := hq
    _ ≤ lamMax * ((maxNodeMultiplicity φ : ℝ) * (x ⬝ᵥ x)) :=
        mul_le_mul_of_nonneg_left hLx hlamMax_nonneg
    _ = (maxNodeMultiplicity φ : ℝ) * lamMax * (x ⬝ᵥ x) := by ring

/-- Lower bound on the smallest eigenvalue of an assembled SPSD matrix over a covering mesh:
`min_e λ_1(A_e) ≤ λ_1(A)`. -/
theorem conditioning_FEM_matrices_min_le {E ιₑ ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ιₑ] [DecidableEq ιₑ] [Nonempty ιₑ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : E → (ιₑ ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {Ae : E → Matrix ιₑ ιₑ ℝ} (hAe : ∀ e, (Ae e).PosSemidef) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun e ↦ (hAe e).isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩) ≤
      (assembleMatrix_posSemidef φ hAe).isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
  set lamMin := Finset.univ.inf' Finset.univ_nonempty
    (fun e ↦ (hAe e).isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)
  have hlamMin_nonneg : 0 ≤ lamMin :=
    (Finset.le_inf'_iff _ _).mpr fun e _ ↦ (hAe e).eigenvaluesInc_nonneg _
  rw [← genEigenvalues_one_right]
  refine le_genEigenvalues_zero_of_forall_le
    (assembleMatrix_posSemidef φ hAe).isHermitian Matrix.PosDef.one fun x hx0 ↦ ?_
  rw [genRayleighQuotient_one_right, Matrix.le_rayleighQuotient_iff hx0]
  have hq := (assembleMatrix_quadForm_bounds φ (fun e ↦ (hAe e).isHermitian) x).1
  have hLx : x ⬝ᵥ x ≤ (globalExtract φ *ᵥ x) ⬝ᵥ (globalExtract φ *ᵥ x) := by
    rw [dotProduct_globalExtract_self, dotProduct]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : (1 : ℝ) ≤ (nodeMultiplicity φ i : ℝ) := by
      exact_mod_cast one_le_nodeMultiplicity φ hcov i
    rw [sq]
    simpa using mul_le_mul_of_nonneg_right h1 (mul_self_nonneg (x i))
  exact le_trans (mul_le_mul_of_nonneg_left hLx hlamMin_nonneg) hq

/-- Upper bound on the condition number of an assembled SPD finite element mass matrix:
`1 ≤ κ(M) ≤ p_max * (max_e λ_m(M_e) / min_e λ_1(M_e))`. -/
theorem upper_cond_M {E ιₑ ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ιₑ] [DecidableEq ιₑ] [Nonempty ιₑ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : E → (ιₑ ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {Me : E → Matrix ιₑ ιₑ ℝ} (hMe : ∀ e, (Me e).PosDef) :
    1 ≤ condNum (assembleMatrix_posDef φ hMe hcov) ∧
    condNum (assembleMatrix_posDef φ hMe hcov) ≤
      (maxNodeMultiplicity φ : ℝ) *
        (Finset.univ.sup' Finset.univ_nonempty
            (fun e ↦ (hMe e).isHermitian.eigenvaluesInc
              ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) /
          Finset.univ.inf' Finset.univ_nonempty
            (fun e ↦ (hMe e).isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)) := by
  set hM := assembleMatrix_posDef φ hMe hcov
  set lamMax := Finset.univ.sup' Finset.univ_nonempty
    (fun e ↦ (hMe e).isHermitian.eigenvaluesInc
      ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
  set lamMin := Finset.univ.inf' Finset.univ_nonempty
    (fun e ↦ (hMe e).isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)
  have hlamMin_pos : 0 < lamMin := by
    rw [Finset.lt_inf'_iff]
    intro e _
    simpa [genEigenvalues_one_right] using genEigenvalues_pos (hMe e) Matrix.PosDef.one
      ⟨0, Fintype.card_pos⟩
  have hlamMax_nonneg : 0 ≤ lamMax := by
    obtain ⟨e₀⟩ := ‹Nonempty E›
    exact le_trans ((hMe e₀).posSemidef.eigenvaluesInc_nonneg _)
      (Finset.le_sup' (fun e ↦ (hMe e).isHermitian.eigenvaluesInc
        ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) (Finset.mem_univ e₀))
  have hmax := conditioning_FEM_matrices_le_pmax_mul φ (fun e ↦ (hMe e).posSemidef)
  have hmin := conditioning_FEM_matrices_min_le φ hcov (fun e ↦ (hMe e).posSemidef)
  refine ⟨one_le_condNum hM, ?_⟩
  rw [condNum_def, ← mul_div_assoc]
  exact div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) hlamMax_nonneg) hmax hlamMin_pos hmin

end FriedBounds

/-! ### Irons–Treharne / Wathen Generalized Eigenvalue Bounds and Local Mass Scaling Helpers -/

section IronsTreharne

/-- Lower bound on the smallest generalized eigenvalue of an assembled matrix pair:
`min_e λ_1(A_e, B_e) ≤ λ_1(A, B)`. -/
theorem bounds_generalized_eig_min {E ιₑ ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ιₑ] [DecidableEq ιₑ] [Nonempty ιₑ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : E → (ιₑ ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {Ae Be : E → Matrix ιₑ ιₑ ℝ}
    (hAe : ∀ e, (Ae e).PosSemidef) (hBe : ∀ e, (Be e).PosDef) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun e ↦ genEigenvalues (hAe e).isHermitian (hBe e) ⟨0, Fintype.card_pos⟩) ≤
      genEigenvalues (assembleMatrix_posSemidef φ hAe).isHermitian
        (assembleMatrix_posDef φ hBe hcov) ⟨0, Fintype.card_pos⟩ := by
  set cMin := Finset.univ.inf' Finset.univ_nonempty
    (fun e ↦ genEigenvalues (hAe e).isHermitian (hBe e) ⟨0, Fintype.card_pos⟩)
  set hA := assembleMatrix_posSemidef φ hAe
  set hB := assembleMatrix_posDef φ hBe hcov
  refine le_genEigenvalues_zero_of_forall_le hA.isHermitian hB fun x hx0 ↦ ?_
  rw [genRayleighQuotient_def]
  have hBx : 0 < x ⬝ᵥ assembleMatrix φ Be *ᵥ x := by
    simpa using hB.dotProduct_mulVec_pos hx0
  rw [le_div_iff₀ hBx, dotProduct_assembleMatrix_mulVec, dotProduct_assembleMatrix_mulVec,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases hxe : x ∘ φ e = 0
  · simp [hxe]
  · have hBxe : 0 < (x ∘ φ e) ⬝ᵥ Be e *ᵥ (x ∘ φ e) := by
      simpa using (hBe e).dotProduct_mulVec_pos hxe
    have hle : cMin ≤ genRayleighQuotient (Ae e) (Be e) (x ∘ φ e) :=
      le_trans (Finset.inf'_le _ (Finset.mem_univ e))
        (genEigenvalues_zero_le_genRayleighQuotient (hAe e).isHermitian (hBe e) hxe)
    rw [genRayleighQuotient_def, le_div_iff₀ hBxe] at hle
    exact hle

/-- Upper bound on the largest generalized eigenvalue of an assembled matrix pair:
`λ_n(A, B) ≤ max_e λ_m(A_e, B_e)`. -/
theorem bounds_generalized_eig_max {E ιₑ ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ιₑ] [DecidableEq ιₑ] [Nonempty ιₑ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : E → (ιₑ ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {Ae Be : E → Matrix ιₑ ιₑ ℝ}
    (hAe : ∀ e, (Ae e).PosSemidef) (hBe : ∀ e, (Be e).PosDef) :
    genEigenvalues (assembleMatrix_posSemidef φ hAe).isHermitian
        (assembleMatrix_posDef φ hBe hcov)
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun e ↦ genEigenvalues (hAe e).isHermitian (hBe e)
          ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  set cMax := Finset.univ.sup' Finset.univ_nonempty
    (fun e ↦ genEigenvalues (hAe e).isHermitian (hBe e)
      ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
  set hA := assembleMatrix_posSemidef φ hAe
  set hB := assembleMatrix_posDef φ hBe hcov
  refine genEigenvalues_last_le_of_forall_le hA.isHermitian hB fun x hx0 ↦ ?_
  rw [genRayleighQuotient_def]
  have hBx : 0 < x ⬝ᵥ assembleMatrix φ Be *ᵥ x := by
    simpa using hB.dotProduct_mulVec_pos hx0
  rw [div_le_iff₀ hBx, dotProduct_assembleMatrix_mulVec, dotProduct_assembleMatrix_mulVec,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases hxe : x ∘ φ e = 0
  · simp [hxe]
  · have hBxe : 0 < (x ∘ φ e) ⬝ᵥ Be e *ᵥ (x ∘ φ e) := by
      simpa using (hBe e).dotProduct_mulVec_pos hxe
    have hle : genRayleighQuotient (Ae e) (Be e) (x ∘ φ e) ≤ cMax :=
      le_trans (genRayleighQuotient_le_genEigenvalues_last (hAe e).isHermitian (hBe e) hxe)
        (Finset.le_sup' (fun e ↦ genEigenvalues (hAe e).isHermitian (hBe e)
          ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) (Finset.mem_univ e))
    rw [genRayleighQuotient_def, div_le_iff₀ hBxe] at hle
    exact hle

/-- Combined element-to-global eigenfrequency ratio bounds for local mass scaling: uniform bounds
`c₁ ≤ λ_1(M̄_e, M_e)` and `λ_m(M̄_e, M_e) ≤ c₂` yield `√c₁ ≤ ω_i / ω̄_i ≤ √c₂` for all modes `i`.
-/
theorem local_eigenfreq_ratio_bounds {E ιₑ ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ιₑ] [DecidableEq ιₑ] [Nonempty ιₑ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : E → (ιₑ ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {Me Mbare : E → Matrix ιₑ ιₑ ℝ}
    (hMe : ∀ e, (Me e).PosDef) (hMbare : ∀ e, (Mbare e).PosDef)
    {c₁ c₂ : ℝ}
    (hlo : ∀ e, c₁ ≤ genEigenvalues (hMbare e).isHermitian (hMe e) ⟨0, Fintype.card_pos⟩)
    (hhi : ∀ e, genEigenvalues (hMbare e).isHermitian (hMe e)
      ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ c₂)
    (i : Fin (Fintype.card ι)) :
    Real.sqrt c₁ ≤
      eigenfreq hK.isHermitian (assembleMatrix_posDef φ hMe hcov) i /
        eigenfreq hK.isHermitian (assembleMatrix_posDef φ hMbare hcov) i ∧
    eigenfreq hK.isHermitian (assembleMatrix_posDef φ hMe hcov) i /
        eigenfreq hK.isHermitian (assembleMatrix_posDef φ hMbare hcov) i ≤
      Real.sqrt c₂ := by
  set hM := assembleMatrix_posDef φ hMe hcov
  set hMbar := assembleMatrix_posDef φ hMbare hcov
  have hmin : c₁ ≤ genEigenvalues hMbar.isHermitian hM ⟨0, Fintype.card_pos⟩ :=
    le_trans ((Finset.le_inf'_iff _ _).mpr fun e _ ↦ hlo e)
      (bounds_generalized_eig_min φ hcov (fun e ↦ (hMbare e).posSemidef) hMe)
  have hmax : genEigenvalues hMbar.isHermitian hM
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ c₂ :=
    le_trans (bounds_generalized_eig_max φ hcov (fun e ↦ (hMbare e).posSemidef) hMe)
      ((Finset.sup'_le_iff _ _).mpr fun e _ ↦ hhi e)
  obtain ⟨hpert_lo, hpert_hi⟩ := eig_pert_bounds_mass hK hM hMbar i
  have hratio : eigenfreq hK.isHermitian hM i / eigenfreq hK.isHermitian hMbar i =
      Real.sqrt (genEigenvalues hK.isHermitian hM i / genEigenvalues hK.isHermitian hMbar i) := by
    rw [eigenfreq_def, eigenfreq_def,
      Real.sqrt_div (le_of_lt (genEigenvalues_pos hK hM i))]
  rw [hratio]
  exact ⟨Real.sqrt_le_sqrt (le_trans hmin hpert_lo), Real.sqrt_le_sqrt (le_trans hpert_hi hmax)⟩

/-- Combined element-to-global condition number ratio bound for local mass scaling: uniform bounds
`0 < c₁ ≤ λ_1(M̄_e, M_e)` and `λ_m(M̄_e, M_e) ≤ c₂` yield `κ(M̄) / κ(M) ≤ c₂ / c₁`. -/
theorem local_cond_ratio_bound {E ιₑ ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ιₑ] [DecidableEq ιₑ] [Nonempty ιₑ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : E → (ιₑ ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {Me Mbare : E → Matrix ιₑ ιₑ ℝ}
    (hMe : ∀ e, (Me e).PosDef) (hMbare : ∀ e, (Mbare e).PosDef)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hlo : ∀ e, c₁ ≤ genEigenvalues (hMbare e).isHermitian (hMe e) ⟨0, Fintype.card_pos⟩)
    (hhi : ∀ e, genEigenvalues (hMbare e).isHermitian (hMe e)
      ⟨Fintype.card ιₑ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ c₂) :
    condNum (assembleMatrix_posDef φ hMbare hcov) / condNum (assembleMatrix_posDef φ hMe hcov) ≤
      c₂ / c₁ := by
  set hM := assembleMatrix_posDef φ hMe hcov
  set hMbar := assembleMatrix_posDef φ hMbare hcov
  have hmin : c₁ ≤ genEigenvalues hMbar.isHermitian hM ⟨0, Fintype.card_pos⟩ :=
    le_trans ((Finset.le_inf'_iff _ _).mpr fun e _ ↦ hlo e)
      (bounds_generalized_eig_min φ hcov (fun e ↦ (hMbare e).posSemidef) hMe)
  have hmax : genEigenvalues hMbar.isHermitian hM
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ c₂ :=
    le_trans (bounds_generalized_eig_max φ hcov (fun e ↦ (hMbare e).posSemidef) hMe)
      ((Finset.sup'_le_iff _ _).mpr fun e _ ↦ hhi e)
  have hc₂ : 0 ≤ c₂ :=
    le_trans (le_of_lt (genEigenvalues_pos hMbar hM _)) hmax
  refine le_trans (conditioning_bound hMbar hM) ?_
  rw [genCondNum_def]
  exact div_le_div₀ hc₂ hmax hc₁ hmin

end IronsTreharne

end Papers.arxiv_2410_23816

end
