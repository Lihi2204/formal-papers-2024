module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Kumar, P. R. Mishra, Susanta
   Samanta, Kishan Chand Gupta, Atul Gaur, "Construction of all MDS and involutory MDS
   matrices", arXiv:2403.10372, https://arxiv.org/abs/2403.10372, DOI:
   https://doi.org/10.3934/amc.2024033. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# MDS Matrices, Involutory Matrices, and Representative Form (Section 2 & Section 3 Setup)

This module formalizes the mathematical preliminaries (Section 2) and foundational matrix
definitions (Section 3) of Kumar, Mishra, Samanta, Gupta, and Gaur,
*"Construction of all MDS and involutory MDS matrices"* (`arXiv:2403.10372`,
DOI `10.3934/amc.2024033`).

## Main definitions

* `Papers.arxiv_2403_10372.IsMDSMatrix`: square MDS matrix over a field, reusing
  `Matrix.IsTotallyRegular` from `CslibFrontier.Foundations.Data.Matrix.TotallyRegular`.
* `Papers.arxiv_2403_10372.IsInvolutory`: square involutory matrix (`M * M = 1`).
* `Papers.arxiv_2403_10372.IsQuadraticResidue`: nonzero squares (`QR(p^m)`) in a field.
* `Papers.arxiv_2403_10372.repMatrix`: bordered `(m + 1) × (m + 1)` representative matrix form (1)
  with all-ones first row and column and lower-right `m × m` block `R`.
* `Papers.arxiv_2403_10372.IsRepMatrix`: predicate characterizing representative matrices
  over `F*`.
* `Papers.arxiv_2403_10372.RepTriple`: triples `(D₁, D₂, M₁)` in `𝒮_n(F)` with nonsingular
  diagonal `D₁`, `D₂` (`D₂ 0 0 = 1`) and representative matrix `M₁`.
* `Papers.arxiv_2403_10372.phiMap`: the correspondence `Φ(D₁, D₂, M₁) = D₁ * M₁ * D₂`.
* `Papers.arxiv_2403_10372.SatisfiesRepConditions`: the five conditions on the `(n - 1) × (n - 1)`
  submatrix `R` in Theorem 3 (`thm:3`, `ℛ_{n - 1}`).

## Main results

* `systematic_code_isMDS_iff`: Theorem 1 (MacWilliams–Sloane p. 321), linking systematic `[I | M]`
  MDS codes (`TauCeti.IsMDS`) to nonsingularity of every square submatrix of `M`
  (`Matrix.IsTotallyRegular`).
* `isMDSMatrix_iff_systematic_code` and `isMDSMatrix_iff_forall_submatrix_det_ne_zero`: Definition 1
  and Fact 1.
* `IsMDSMatrix.diagonal_mul_mul_diagonal` and `isMDSMatrix_diagonal_mul_mul_diagonal_iff`:
  Lemma 1 (`Lemma_DMD_MDS`), invariance of MDS matrices under nonsingular diagonal scaling.
* `isInvolutory_iff_eq_inv`: equivalence of `M^2 = I` and `M = M⁻¹` (Definition 2).
* `isQuadraticResidue_of_char_two` and `card_quadraticResidues_of_char_ne_two`: finite-field
  quadratic residue properties from Section 2.
-/

public section

namespace Papers.arxiv_2403_10372

open TauCeti
open scoped Matrix

/-! ### Section 2: MDS matrices, involutory matrices, and quadratic residues -/

section SystematicCriterion

private def sumSubsetEquiv {α β : Type*} (s : Set (α ⊕ β)) :
    s ≃ ↥(Sum.inl ⁻¹' s) ⊕ ↥(Sum.inr ⁻¹' s) where
  toFun := fun ⟨u, hu⟩ ↦ match u, hu with
    | Sum.inl a, ha => Sum.inl ⟨a, ha⟩
    | Sum.inr b, hb => Sum.inr ⟨b, hb⟩
  invFun := fun
    | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, ha⟩
    | Sum.inr ⟨b, hb⟩ => ⟨Sum.inr b, hb⟩
  left_inv := fun ⟨u, _⟩ ↦ by cases u <;> rfl
  right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

private lemma det_ne_zero_iff_vecMul_eq_zero {F σ : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (M : Matrix σ σ F) : M.det ≠ 0 ↔ ∀ w : σ → F, w ᵥ* M = 0 → w = 0 := by
  rw [← Matrix.det_transpose, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  constructor
  · intro hu w hw
    have hdet : Mᵀ.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det Mᵀ).mp hu)
    exact Matrix.eq_zero_of_mulVec_eq_zero hdet (by simpa [Matrix.mulVec_transpose] using hw)
  · intro hker
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    obtain ⟨w, hw0, hmw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hw0 (hker w (by simpa [Matrix.mulVec_transpose] using hmw))

private lemma ker_one_fromCols_compl_iff {F ρ τ : Type*} [Field F] [Fintype ρ]
    (P : Matrix ρ τ F) (A : Set ρ) (B : Set τ) [Fintype A] :
    (∀ w : ρ → F, (∀ i ∉ A, w i = 0) → (∀ j ∈ B, (w ᵥ* P) j = 0) → w = 0) ↔
      (∀ z : A → F, z ᵥ* P.submatrix Subtype.val (Subtype.val : B → τ) = 0 → z = 0) := by
  classical
  have hinst : ‹Fintype A› = Subtype.fintype (· ∈ A) := Subsingleton.elim _ _
  subst hinst
  constructor
  · intro h z hz
    let w : ρ → F := fun i ↦ if hi : i ∈ A then z ⟨i, hi⟩ else 0
    have hw_out : ∀ i ∉ A, w i = 0 := fun i hi ↦ by simp [w, hi]
    have hw_B : ∀ j ∈ B, (w ᵥ* P) j = 0 := fun j hj ↦ by
      have hsplit := Fintype.sum_subtype_add_sum_subtype (· ∈ A) (fun i ↦ w i * P i j)
      have hout : (∑ x : {i : ρ // i ∉ A}, w x.1 * P x.1 j) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [hw_out x.1 x.2, zero_mul]
      have hin : (∑ x : {i : ρ // i ∈ A}, w x.1 * P x.1 j) =
          (z ᵥ* P.submatrix Subtype.val (Subtype.val : B → τ)) ⟨j, hj⟩ :=
        Finset.sum_congr rfl fun x _ ↦ by simp [w, x.2]
      rw [hout, add_zero, hin, congrFun hz ⟨j, hj⟩] at hsplit
      exact hsplit.symm
    have hw0 := h w hw_out hw_B
    exact funext fun x ↦ by simpa [w, x.2] using congrFun hw0 x.1
  · intro h w hw_out hw_B
    let z : A → F := fun x ↦ w x.1
    have hz : z ᵥ* P.submatrix Subtype.val (Subtype.val : B → τ) = 0 := funext fun ⟨j, hj⟩ ↦ by
      have hsplit := Fintype.sum_subtype_add_sum_subtype (· ∈ A) (fun i ↦ w i * P i j)
      have hout : (∑ x : {i : ρ // i ∉ A}, w x.1 * P x.1 j) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [hw_out x.1 x.2, zero_mul]
      rw [hout, add_zero] at hsplit
      exact hsplit.trans (hw_B j hj)
    have hz0 := h z hz
    exact funext fun i ↦ if hi : i ∈ A then congrFun hz0 ⟨i, hi⟩ else hw_out i hi

/-- Systematic MDS criterion (`TauCeti.IsMDS` ↔ `Matrix.IsTotallyRegular`): over a nonempty finite
row index type `ρ`, the code generated by `[I | P]` is MDS if and only if `P` is totally regular. -/
theorem isMDS_generatedBy_one_fromCols_iff_isTotallyRegular {F ρ τ : Type*}
    [Field F] [DecidableEq F] [Fintype ρ] [Fintype τ] [DecidableEq ρ] [Nonempty ρ]
    (P : Matrix ρ τ F) :
    TauCeti.IsMDS (Matrix.fromCols (1 : Matrix ρ ρ F) P).generatedBy ↔ P.IsTotallyRegular := by
  classical
  set G := Matrix.fromCols (1 : Matrix ρ ρ F) P
  have hli : LinearIndependent F G.row := Matrix.linearIndependent_row_one_fromCols P
  have hG : G.generatedBy.IsGeneratorMatrix G := Matrix.isGeneratorMatrix_generatedBy G
  have hdim : Module.finrank F G.generatedBy = Fintype.card ρ :=
    (LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli).symm
  have hpos : 0 < Fintype.card ρ := Fintype.card_pos
  have hne_bot : G.generatedBy ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hdim; omega
  rw [isMDS_iff_forall_isInformationSet hne_bot]
  have hinfo_iff : ∀ (s : Set (ρ ⊕ τ)), s.ncard = Fintype.card ρ →
      (IsInformationSet G.generatedBy s ↔
        ∀ w : ρ → F, (∀ i, Sum.inl i ∈ s → w i = 0) →
          (∀ j, Sum.inr j ∈ s → (w ᵥ* P) j = 0) → w = 0) := by
    intro s hs
    let enc : (ρ → F) ≃ₗ[F] G.generatedBy := hG.encodingEquiv hli
    let M : Matrix ρ s F := G.submatrix id Subtype.val
    have hcomp : ((fun x : G.generatedBy ↦ fun i : s ↦ (x : ρ ⊕ τ → F) i) ∘ enc) =
        M.vecMulLinear := by ext a i; simp [enc, M, Matrix.vecMul_apply, dotProduct]
    rw [isInformationSet_def, ← Function.Bijective.of_comp_iff _ enc.bijective, hcomp]
    have hfin : Module.finrank F (ρ → F) = Module.finrank F (s → F) := by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Set.fintypeCard_eq_ncard, hs]
    have hker_eq : (∀ w : ρ → F, w ᵥ* M = 0 → w = 0) ↔
        (∀ w : ρ → F, (∀ i, Sum.inl i ∈ s → w i = 0) →
          (∀ j, Sum.inr j ∈ s → (w ᵥ* P) j = 0) → w = 0) := by
      refine forall_congr' fun w ↦ ⟨fun hw h1 h2 ↦ hw (funext fun ⟨u, hu⟩ ↦ ?_), fun hw hM ↦ ?_⟩
      · rcases u with i | j
        · have h1i := h1 i hu
          have hv1 : (w ᵥ* (1 : Matrix ρ ρ F)) i = w i := congrFun (Matrix.vecMul_one w) i
          simpa [M, G, Matrix.vecMul, dotProduct] using hv1.trans h1i
        · exact h2 j hu
      · refine hw (fun i hi ↦ ?_) (fun j hj ↦ congrFun hM ⟨Sum.inr j, hj⟩)
        have hMi := congrFun hM ⟨Sum.inl i, hi⟩
        have hv1 : (w ᵥ* (1 : Matrix ρ ρ F)) i = w i := congrFun (Matrix.vecMul_one w) i
        simpa [M, G, Matrix.vecMul, dotProduct] using hv1.symm.trans hMi
    rw [← hker_eq]
    refine ⟨fun hbij w hw ↦ hbij.1 (by change w ᵥ* M = 0 ᵥ* M; rw [Matrix.zero_vecMul]; exact hw),
      fun hker ↦ ?_⟩
    have hinj : Function.Injective M.vecMulLinear := fun x y hxy ↦
      sub_eq_zero.mp (hker (x - y) (by rw [Matrix.sub_vecMul]; exact sub_eq_zero.mpr hxy))
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  constructor
  · intro hmds k f g hf hg
    let A : Set ρ := Set.range f
    let B : Set τ := Set.range g
    let s : Set (ρ ⊕ τ) := {u | Sum.rec (· ∉ A) (· ∈ B) u}
    have hA_card : A.ncard = k := by rw [Set.ncard_range_of_injective hf, Nat.card_fin]
    have hB_card : B.ncard = k := by rw [Set.ncard_range_of_injective hg, Nat.card_fin]
    have hk_le : k ≤ Fintype.card ρ := by
      rw [← hA_card]; exact (Set.ncard_le_ncard (Set.subset_univ A)).trans (by simp)
    have hs_card : s.ncard = Fintype.card ρ := by
      have hc := Fintype.card_congr (sumSubsetEquiv s)
      rw [Fintype.card_sum, Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard,
        Set.fintypeCard_eq_ncard] at hc
      have hcompl := Set.ncard_add_ncard_compl A
      rw [Nat.card_eq_fintype_card, hA_card] at hcompl
      change _ = (Aᶜ : Set ρ).ncard + B.ncard at hc; omega
    have hinfo := (hinfo_iff s hs_card).mp (hmds s (hs_card.trans hdim.symm))
    have hkerP := (ker_one_fromCols_compl_iff P A B).mp hinfo
    rw [det_ne_zero_iff_vecMul_eq_zero]
    intro u hu
    let ef : Fin k ≃ A := Equiv.ofInjective f hf
    let z : A → F := u ∘ ef.symm
    have hz0 : z ᵥ* P.submatrix Subtype.val (Subtype.val : B → τ) = 0 := funext fun ⟨j, hj⟩ ↦ by
      obtain ⟨v, rfl⟩ : ∃ v : Fin k, g v = j := hj
      have huv := congrFun hu v
      simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply] at huv ⊢
      refine (Fintype.sum_equiv ef.symm _ _ fun x ↦ ?_).trans huv
      have hfx : f (ef.symm x) = x.1 := congrArg Subtype.val (ef.apply_symm_apply x)
      simp [z, hfx]
    have hz_eq := hkerP z hz0
    exact funext fun r ↦ by simpa [z] using congrFun hz_eq (ef r)
  · intro hP s hs
    rw [hdim] at hs
    set s₁ : Set ρ := Sum.inl ⁻¹' s
    set s₂ : Set τ := Sum.inr ⁻¹' s
    set A : Set ρ := s₁ᶜ
    have hcard_s : Fintype.card s₁ + Fintype.card s₂ = Fintype.card ρ := by
      have hc := Fintype.card_congr (sumSubsetEquiv s)
      rw [Fintype.card_sum, Set.fintypeCard_eq_ncard, hs] at hc; exact hc.symm
    have hcard_eq : Fintype.card A = Fintype.card s₂ := by
      have hcompl := Set.ncard_add_ncard_compl s₁
      rw [Nat.card_eq_fintype_card, ← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard]
        at hcompl
      change Fintype.card ↥s₁ᶜ = _
      omega
    let e : s₂ ≃ A := (Fintype.equivOfCardEq hcard_eq).symm
    have hkerA : ∀ z : A → F, z ᵥ* P.submatrix Subtype.val (Subtype.val : s₂ → τ) = 0 → z = 0 :=
      fun z hz ↦ by
        have hdet := (Matrix.isTotallyRegular_iff_fintype P).mp hP s₂
          (Subtype.val ∘ e) (Subtype.val : s₂ → τ)
          (Subtype.val_injective.comp e.injective) Subtype.val_injective
        have hze0 : (z ∘ e) ᵥ* P.submatrix (Subtype.val ∘ e) (Subtype.val : s₂ → τ) = 0 :=
          funext fun j ↦ (e.sum_comp (fun x : A ↦ z x * P x.1 j.1)).trans (congrFun hz j)
        have hze := (det_ne_zero_iff_vecMul_eq_zero _).mp hdet (z ∘ e) hze0
        exact funext fun x ↦ by simpa using congrFun hze (e.symm x)
    have hkerW := (ker_one_fromCols_compl_iff P A s₂).mpr hkerA
    rw [hinfo_iff s hs]
    exact fun w h1 h2 ↦ hkerW w (fun i hi ↦ h1 i (not_not.mp hi)) h2

end SystematicCriterion

section Preliminaries

variable {F : Type*} [Field F]

/-- **Theorem 1** (MacWilliams–Sloane, p. 321; `main.tex:126-128`): a systematic linear code with
generator matrix `[I | M]` (for a `k × (n - k)` matrix `M` with `k ≥ 1`) is MDS if and only if
every square submatrix of `M` (of order `1 ≤ s ≤ min k (n - k)`) is nonsingular. -/
theorem systematic_code_isMDS_iff {ρ τ : Type*} [Fintype ρ] [Fintype τ]
    [DecidableEq ρ] [DecidableEq F] [Nonempty ρ] (M : Matrix ρ τ F) :
    TauCeti.IsMDS (Matrix.fromCols (1 : Matrix ρ ρ F) M).generatedBy ↔
      ∀ (s : ℕ), 1 ≤ s → s ≤ min (Fintype.card ρ) (Fintype.card τ) →
        ∀ (f : Fin s → ρ) (g : Fin s → τ),
          Function.Injective f → Function.Injective g → (M.submatrix f g).det ≠ 0 := by
  rw [isMDS_generatedBy_one_fromCols_iff_isTotallyRegular]
  constructor
  · intro h s _ _ f g hf hg
    exact h s f g hf hg
  · intro h s f g hf hg
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · have hsρ : s ≤ Fintype.card ρ := by
        simpa using Fintype.card_le_of_injective f hf
      have hsτ : s ≤ Fintype.card τ := by
        simpa using Fintype.card_le_of_injective g hg
      exact h s hs (le_min hsρ hsτ) f g hf hg

/-- **Definition 1 / Fact 1** (`main.tex:130-138`): an `n × n` matrix `M` over a field `F` is an
**MDS matrix** if every square submatrix of `M` is nonsingular (`Matrix.IsTotallyRegular`,
equivalent for `n ≥ 1` to `[I | M]` generating a `[2n, n]` MDS linear code). -/
abbrev IsMDSMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : Prop :=
  M.IsTotallyRegular

/-- **Definition 1 ↔ Fact 1** (`main.tex:130-138`): for `n ≥ 1`, `M` is an MDS matrix if and only
if `[I | M]` generates a `[2n, n]` MDS linear code. -/
theorem isMDSMatrix_iff_systematic_code [DecidableEq F] {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) F) :
    IsMDSMatrix M ↔
      TauCeti.IsMDS (Matrix.fromCols (1 : Matrix (Fin n) (Fin n) F) M).generatedBy :=
  (isMDS_generatedBy_one_fromCols_iff_isTotallyRegular M).symm

/-- **Fact 1** (`main.tex:136-138`): `M` is an MDS matrix if and only if every square submatrix of
`M` has nonzero determinant. -/
theorem isMDSMatrix_iff_forall_submatrix_det_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    IsMDSMatrix M ↔
      ∀ (s : ℕ) (f g : Fin s → Fin n),
        Function.Injective f → Function.Injective g → (M.submatrix f g).det ≠ 0 :=
  Iff.rfl

/-- Every MDS matrix is nonsingular (`det M ≠ 0`). -/
theorem IsMDSMatrix.det_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) F} (hM : IsMDSMatrix M) :
    M.det ≠ 0 := by
  simpa using hM n id id Function.injective_id Function.injective_id

/-- Every MDS matrix is invertible (`IsUnit M`). -/
theorem IsMDSMatrix.isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) F} (hM : IsMDSMatrix M) :
    IsUnit M :=
  (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM.det_ne_zero)

/-- Every entry of an MDS matrix is nonzero. -/
theorem IsMDSMatrix.entry_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) F} (hM : IsMDSMatrix M)
    (i j : Fin n) : M i j ≠ 0 :=
  hM.apply_ne_zero i j

/-- Right-multiplying an MDS matrix by a nonsingular diagonal matrix preserves the MDS property. -/
theorem IsMDSMatrix.mul_diagonal {n : ℕ} {M : Matrix (Fin n) (Fin n) F} (hM : IsMDSMatrix M)
    {d : Fin n → F} (hd : ∀ j, d j ≠ 0) : IsMDSMatrix (M * Matrix.diagonal d) := by
  intro s f g hf hg
  have hsub : (M * Matrix.diagonal d).submatrix f g = M.submatrix f g * Matrix.diagonal (d ∘ g) :=
    Matrix.ext fun _ _ ↦ by simp [Matrix.mul_diagonal]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (hM s f g hf hg) (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hd (g v))

/-- Left-multiplying an MDS matrix by a nonsingular diagonal matrix preserves the MDS property. -/
theorem IsMDSMatrix.diagonal_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) F} (hM : IsMDSMatrix M)
    {d : Fin n → F} (hd : ∀ i, d i ≠ 0) : IsMDSMatrix (Matrix.diagonal d * M) := by
  change (Matrix.diagonal d * M).IsTotallyRegular
  rw [← Matrix.transpose_isTotallyRegular_iff, Matrix.transpose_mul, Matrix.diagonal_transpose]
  exact IsMDSMatrix.mul_diagonal hM.transpose hd

/-- **Lemma 1** (`Lemma_DMD_MDS`, `main.tex:142-144`): if `M` is an MDS matrix and `D₁`, `D₂` are
nonsingular diagonal matrices, then `D₁ * M * D₂` is also an MDS matrix. -/
theorem IsMDSMatrix.diagonal_mul_mul_diagonal {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hM : IsMDSMatrix M) {d₁ d₂ : Fin n → F} (hd₁ : ∀ i, d₁ i ≠ 0) (hd₂ : ∀ j, d₂ j ≠ 0) :
    IsMDSMatrix (Matrix.diagonal d₁ * M * Matrix.diagonal d₂) :=
  (hM.diagonal_mul hd₁).mul_diagonal hd₂

/-- Nonsingular pre- and post-diagonal scaling preserves and reflects the MDS property. -/
theorem isMDSMatrix_diagonal_mul_mul_diagonal_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) F)
    {d₁ d₂ : Fin n → F} (hd₁ : ∀ i, d₁ i ≠ 0) (hd₂ : ∀ j, d₂ j ≠ 0) :
    IsMDSMatrix (Matrix.diagonal d₁ * M * Matrix.diagonal d₂) ↔ IsMDSMatrix M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.diagonal_mul_mul_diagonal hd₁ hd₂⟩
  have hinv := h.diagonal_mul_mul_diagonal (fun i ↦ inv_ne_zero (hd₁ i))
    (fun j ↦ inv_ne_zero (hd₂ j))
  have h1 : Matrix.diagonal (fun i ↦ (d₁ i)⁻¹) * Matrix.diagonal d₁ = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    exact inv_mul_cancel₀ (hd₁ i)
  have h2 : Matrix.diagonal d₂ * Matrix.diagonal (fun j ↦ (d₂ j)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with j
    exact mul_inv_cancel₀ (hd₂ j)
  have heq : Matrix.diagonal (fun i ↦ (d₁ i)⁻¹) *
      (Matrix.diagonal d₁ * M * Matrix.diagonal d₂) *
      Matrix.diagonal (fun j ↦ (d₂ j)⁻¹) = M := by
    calc
      Matrix.diagonal (fun i ↦ (d₁ i)⁻¹) *
          (Matrix.diagonal d₁ * M * Matrix.diagonal d₂) *
          Matrix.diagonal (fun j ↦ (d₂ j)⁻¹)
        = (Matrix.diagonal (fun i ↦ (d₁ i)⁻¹) * Matrix.diagonal d₁) * M *
            (Matrix.diagonal d₂ * Matrix.diagonal (fun j ↦ (d₂ j)⁻¹)) := by
          simp only [Matrix.mul_assoc]
      _ = 1 * M * 1 := by rw [h1, h2]
      _ = M := by simp
  rwa [heq] at hinv

/-- **Definition 2** (`main.tex:148-150`): a square matrix `M` is **involutory** if `M^2 = I`. -/
def IsInvolutory {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : Prop :=
  M * M = 1

/-- `M` is involutory if and only if `M * M = 1`. -/
theorem isInvolutory_iff_mul_self {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    IsInvolutory M ↔ M * M = 1 := Iff.rfl

/-- An involutory matrix satisfies `M * M = 1`. -/
theorem IsInvolutory.mul_self {n : ℕ} {M : Matrix (Fin n) (Fin n) F} (hM : IsInvolutory M) :
    M * M = 1 := hM

/-- Every involutory matrix is nonsingular (`det M ≠ 0`). -/
theorem IsInvolutory.det_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) F} (hM : IsInvolutory M) :
    M.det ≠ 0 := by
  intro h0
  have h1 : (M * M).det = 1 := by rw [hM.mul_self, Matrix.det_one]
  rw [Matrix.det_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

/-- Every involutory matrix is invertible. -/
theorem IsInvolutory.isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) F} (hM : IsInvolutory M) :
    IsUnit M :=
  (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM.det_ne_zero)

/-- An involutory matrix equals its own matrix inverse. -/
theorem IsInvolutory.inv_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) F} (hM : IsInvolutory M) :
    M⁻¹ = M := by
  have hmul : M⁻¹ * (M * M) = M⁻¹ * 1 := congrArg (M⁻¹ * ·) hM.mul_self
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM.det_ne_zero),
    Matrix.one_mul, Matrix.mul_one] at hmul
  exact hmul.symm

/-- **Definition 2 equivalence** (`main.tex:148-150`): `M` is involutory if and only if `M` is
nonsingular and `M = M⁻¹`. -/
theorem isInvolutory_iff_eq_inv {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    IsInvolutory M ↔ IsUnit M ∧ M = M⁻¹ := by
  refine ⟨fun h ↦ ⟨h.isUnit, h.inv_eq.symm⟩, fun ⟨hu, hinv⟩ ↦ ?_⟩
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hu
  change M * M = 1
  conv_rhs => rw [← Matrix.mul_nonsing_inv M hdet]
  rw [← hinv]

/-- **Quadratic residue** (`main.tex:152`, `QR(p^m)`): a nonzero field element `s` that is the
square of a nonzero element in `F`. -/
def IsQuadraticResidue (s : F) : Prop :=
  ∃ x : F, x ≠ 0 ∧ x ^ 2 = s

/-- `s` is a quadratic residue if and only if `s ≠ 0` and `IsSquare s`. -/
theorem isQuadraticResidue_iff (s : F) :
    IsQuadraticResidue s ↔ s ≠ 0 ∧ IsSquare s := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨pow_ne_zero 2 hx, ⟨x, by ring⟩⟩
  · rintro ⟨hs, x, rfl⟩
    have hx : x ≠ 0 := fun h0 ↦ hs (by simp [h0])
    exact ⟨x, hx, by ring⟩

/-- A nonzero square `x ^ 2` is a quadratic residue. -/
theorem isQuadraticResidue_of_sq {x s : F} (hx : x ≠ 0) (hxs : x ^ 2 = s) :
    IsQuadraticResidue s := ⟨x, hx, hxs⟩

/-- In a finite field of characteristic `2`, every nonzero element is a quadratic residue
(`main.tex:152`). -/
theorem isQuadraticResidue_of_char_two [Finite F] (hchar : ringChar F = 2)
    {s : F} (hs : s ≠ 0) : IsQuadraticResidue s := by
  have _ := Fintype.ofFinite F
  exact (isQuadraticResidue_iff s).mpr ⟨hs, FiniteField.isSquare_of_char_two hchar s⟩

/-- In a finite field of odd characteristic (`ringChar F ≠ 2`), the number of quadratic residues
is `(Fintype.card F - 1) / 2` (`main.tex:152`). -/
theorem card_quadraticResidues_of_char_ne_two [Fintype F] (hchar : ringChar F ≠ 2) :
    Nat.card { s : F // IsQuadraticResidue s } = (Fintype.card F - 1) / 2 := by
  classical
  let sq : Fˣ →* Fˣ :=
    { toFun := fun u ↦ u ^ 2
      map_one' := one_pow 2
      map_mul' := fun a b ↦ mul_pow a b 2 }
  have hker : (MonoidHom.ker sq : Set Fˣ) = {1, -1} := by
    ext u
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, sq, MonoidHom.coe_mk, OneHom.coe_mk,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hu
      have hval : (u : F) ^ 2 = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu
      rcases sq_eq_one_iff.mp hval with h1 | hm1
      · left; exact Units.ext h1
      · right; exact Units.ext hm1
    · rintro (rfl | rfl) <;> simp
  have hneg_ne : (-1 : Fˣ) ≠ 1 := by
    intro h
    have h1 : (-1 : F) = 1 := congrArg Units.val h
    have h2 : (2 : F) = 0 := by
      calc
        (2 : F) = 1 + 1 := by ring
        _ = 1 + (-1) := by rw [h1]
        _ = 0 := add_neg_cancel 1
    have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa using h2)
    have hp : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
    exact hchar ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have hker_card : Nat.card (MonoidHom.ker sq) = 2 := by
    change Nat.card (MonoidHom.ker sq : Set Fˣ) = 2
    rw [hker, Nat.card_coe_set_eq, Set.ncard_pair hneg_ne.symm]
  have hcard_units : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hmul := Subgroup.card_mul_index (MonoidHom.ker sq)
  have hrange_eq : Nat.card (MonoidHom.range sq) = (MonoidHom.ker sq).index := by
    have heq := QuotientGroup.quotientKerEquivRange sq
    rw [← Nat.card_congr heq.toEquiv, Subgroup.index_eq_card]
  have hmul2 : 2 * Nat.card (MonoidHom.range sq) = Fintype.card F - 1 := by
    rw [hrange_eq, ← hker_card, ← hcard_units, hmul]
  have hbij : Nat.card { s : F // IsQuadraticResidue s } = Nat.card (MonoidHom.range sq) := by
    refine Nat.card_congr ?_
    refine
      { toFun := fun ⟨s, hs⟩ ↦
          ⟨Units.mk0 s ((isQuadraticResidue_iff s).mp hs).1, ?_⟩
        invFun := fun ⟨u, hu⟩ ↦ ⟨u.1, ?_⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Units.ext rfl) }
    · rcases hs with ⟨x, hx, hxs⟩
      exact ⟨Units.mk0 x hx, Units.ext (by simpa [sq] using hxs)⟩
    · rcases hu with ⟨x, hxu⟩
      exact ⟨x.1, x.ne_zero, by simpa [sq] using congrArg Units.val hxu⟩
  omega

end Preliminaries

/-! ### Section 3: Representative matrices, diagonal sets, and `Φ` -/

section RepresentativeForm

variable {F : Type*}

/-- Every entry of `M` is nonzero (`𝒯_n(F)`, `main.tex:215`). -/
def HasAllNonzeroEntries [Zero F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j : Fin n, M i j ≠ 0

/-- Characterization of `HasAllNonzeroEntries`. -/
theorem hasAllNonzeroEntries_iff [Zero F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    HasAllNonzeroEntries M ↔ ∀ i j : Fin n, M i j ≠ 0 := Iff.rfl

/-- Every entry of a matrix with `HasAllNonzeroEntries` is nonzero. -/
theorem HasAllNonzeroEntries.apply_ne_zero [Zero F] {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hM : HasAllNonzeroEntries M) (i j : Fin n) : M i j ≠ 0 := hM i j

/-- Every MDS matrix has all nonzero entries. -/
theorem IsMDSMatrix.hasAllNonzeroEntries [Field F] {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hM : IsMDSMatrix M) : HasAllNonzeroEntries M :=
  fun i j ↦ hM.entry_ne_zero i j

/-- The `(m + 1) × (m + 1)` **representative matrix form** `(1)` (`main.tex:156-164`) bordered by
an all-ones first row and first column around an `m × m` matrix `R`. -/
def repMatrix [One F] {m : ℕ} (R : Matrix (Fin m) (Fin m) F) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  Matrix.of fun i j ↦ Fin.cases 1 (fun i' ↦ Fin.cases 1 (fun j' ↦ R i' j') j) i

@[simp]
theorem repMatrix_zero_left [One F] {m : ℕ} (R : Matrix (Fin m) (Fin m) F) (j : Fin (m + 1)) :
    repMatrix R 0 j = 1 := by rfl

@[simp]
theorem repMatrix_zero_right [One F] {m : ℕ} (R : Matrix (Fin m) (Fin m) F) (i : Fin (m + 1)) :
    repMatrix R i 0 = 1 := by
  refine Fin.cases rfl (fun _ ↦ rfl) i

@[simp]
theorem repMatrix_succ_succ [One F] {m : ℕ} (R : Matrix (Fin m) (Fin m) F) (i j : Fin m) :
    repMatrix R i.succ j.succ = R i j := by rfl

/-- Extracting the lower-right `m × m` block from `repMatrix R` recovers `R`. -/
@[simp]
theorem submatrix_repMatrix_succ [One F] {m : ℕ} (R : Matrix (Fin m) (Fin m) F) :
    (repMatrix R).submatrix Fin.succ Fin.succ = R := by
  ext i j
  rfl

/-- `M` is a **representative matrix** over `F*` (`main.tex:170-182`): all entries are nonzero,
and the first row and first column consist entirely of `1`s. -/
def IsRepMatrix [Zero F] [One F] {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) F) : Prop :=
  HasAllNonzeroEntries M ∧ (∀ j : Fin n, M 0 j = 1) ∧ (∀ i : Fin n, M i 0 = 1)

/-- Characterization of `IsRepMatrix`. -/
theorem isRepMatrix_iff [Zero F] [One F] {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) F) :
    IsRepMatrix M ↔ HasAllNonzeroEntries M ∧ (∀ j : Fin n, M 0 j = 1) ∧ (∀ i : Fin n, M i 0 = 1) :=
  Iff.rfl

theorem IsRepMatrix.entry_ne_zero [Zero F] [One F] {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) F} (hM : IsRepMatrix M) (i j : Fin n) : M i j ≠ 0 :=
  hM.1 i j

theorem IsRepMatrix.zero_left [Zero F] [One F] {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) F} (hM : IsRepMatrix M) (j : Fin n) : M 0 j = 1 :=
  hM.2.1 j

theorem IsRepMatrix.zero_right [Zero F] [One F] {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) F} (hM : IsRepMatrix M) (i : Fin n) : M i 0 = 1 :=
  hM.2.2 i

/-- Every `(m + 1) × (m + 1)` representative matrix equals `repMatrix` of its lower-right
`m × m` submatrix. -/
theorem IsRepMatrix.eq_repMatrix_submatrix [Zero F] [One F] {m : ℕ}
    {M : Matrix (Fin (m + 1)) (Fin (m + 1)) F} (hM : IsRepMatrix M) :
    M = repMatrix (M.submatrix Fin.succ Fin.succ) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j' ↦ rfl) j) i
  · exact hM.zero_left j
  · exact hM.zero_right i'.succ

/-- `repMatrix R` is a representative matrix if and only if every entry of `R` is nonzero
(over a nontrivial ring with `0` and `1`). -/
theorem isRepMatrix_repMatrix_iff [Zero F] [One F] [NeZero (1 : F)] {m : ℕ}
    (R : Matrix (Fin m) (Fin m) F) :
    IsRepMatrix (repMatrix R) ↔ HasAllNonzeroEntries R := by
  constructor
  · intro h i j
    simpa using h.entry_ne_zero i.succ j.succ
  · intro h
    refine ⟨fun i j ↦ ?_, repMatrix_zero_left R, repMatrix_zero_right R⟩
    refine Fin.cases (by simp) (fun i' ↦ Fin.cases (by simp) (fun j' ↦ h i' j') j) i

/-- **Triples `𝒮_n(F)`** (`main.tex:215`): diagonal vectors `lam`, `theta` with nonzero entries
and `theta 0 = 1`, paired with a representative matrix `mat`. -/
@[ext]
structure RepTriple (n : ℕ) [NeZero n] (F : Type*) [Zero F] [One F] where
  /-- Diagonal entries of `D₁ = Diag(λ₁, …, λₙ)`. -/
  lam : Fin n → F
  /-- Diagonal entries of `D₂ = Diag(1, θ₂, …, θₙ)`. -/
  theta : Fin n → F
  /-- All diagonal entries of `D₁` are nonzero. -/
  lam_ne_zero : ∀ i : Fin n, lam i ≠ 0
  /-- All diagonal entries of `D₂` are nonzero. -/
  theta_ne_zero : ∀ j : Fin n, theta j ≠ 0
  /-- The first entry of `D₂` is `1`. -/
  theta_zero : theta 0 = 1
  /-- The representative matrix `M₁`. -/
  mat : Matrix (Fin n) (Fin n) F
  /-- `M₁` is in representative form with nonzero entries. -/
  isRep : IsRepMatrix mat

/-- The correspondence `Φ(D₁, D₂, M₁) = D₁ * M₁ * D₂` (`main.tex:215`). -/
def phiMap [CommRing F] {n : ℕ} [NeZero n] (t : RepTriple n F) :
    Matrix (Fin n) (Fin n) F :=
  Matrix.diagonal t.lam * t.mat * Matrix.diagonal t.theta

/-- Matrix product formula for `phiMap`. -/
theorem phiMap_eq [CommRing F] {n : ℕ} [NeZero n] (t : RepTriple n F) :
    phiMap t = Matrix.diagonal t.lam * t.mat * Matrix.diagonal t.theta := by rfl

/-- Entrywise formula for `Φ(D₁, D₂, M₁)`: `(Φ(D₁, D₂, M₁))_{i,j} = λᵢ · M₁_{i,j} · θⱼ`. -/
@[simp]
theorem phiMap_apply [CommRing F] {n : ℕ} [NeZero n] (t : RepTriple n F) (i j : Fin n) :
    phiMap t i j = t.lam i * t.mat i j * t.theta j := by
  simp [phiMap, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]

/-- The diagonal matrix set `𝒟_n^{(1)}` (`main.tex:410`): all nonsingular diagonal matrices. -/
def diagSet1 (n : ℕ) (R : Type*) [Zero R] : Set (Matrix (Fin n) (Fin n) R) :=
  { D | ∃ lam : Fin n → R, (∀ i, lam i ≠ 0) ∧ D = Matrix.diagonal lam }

/-- Membership characterization for `diagSet1`. -/
theorem mem_diagSet1_iff {n : ℕ} {R : Type*} [Zero R] {D : Matrix (Fin n) (Fin n) R} :
    D ∈ diagSet1 n R ↔ ∃ lam : Fin n → R, (∀ i, lam i ≠ 0) ∧ D = Matrix.diagonal lam := Iff.rfl

/-- The diagonal matrix set `𝒟_n^{(2)}` (`main.tex:410`): nonsingular diagonal matrices with first
entry `1`. -/
def diagSet2 (n : ℕ) [NeZero n] (R : Type*) [Zero R] [One R] :
    Set (Matrix (Fin n) (Fin n) R) :=
  { D | ∃ theta : Fin n → R, theta 0 = 1 ∧ (∀ j, theta j ≠ 0) ∧ D = Matrix.diagonal theta }

/-- Membership characterization for `diagSet2`. -/
theorem mem_diagSet2_iff {n : ℕ} [NeZero n] {R : Type*} [Zero R] [One R]
    {D : Matrix (Fin n) (Fin n) R} :
    D ∈ diagSet2 n R ↔
      ∃ theta : Fin n → R, theta 0 = 1 ∧ (∀ j, theta j ≠ 0) ∧ D = Matrix.diagonal theta := Iff.rfl

/-- The diagonal matrix set `𝒟_{α,n}` (`main.tex:410`): nonsingular diagonal matrices with first
entry `α`. -/
def diagSetAlpha (n : ℕ) [NeZero n] {R : Type*} [Zero R] (α : R) :
    Set (Matrix (Fin n) (Fin n) R) :=
  { D | ∃ lam : Fin n → R, lam 0 = α ∧ (∀ i, lam i ≠ 0) ∧ D = Matrix.diagonal lam }

/-- Membership characterization for `diagSetAlpha`. -/
theorem mem_diagSetAlpha_iff {n : ℕ} [NeZero n] {R : Type*} [Zero R] {α : R}
    {D : Matrix (Fin n) (Fin n) R} :
    D ∈ diagSetAlpha n α ↔
      ∃ lam : Fin n → R, lam 0 = α ∧ (∀ i, lam i ≠ 0) ∧ D = Matrix.diagonal lam := Iff.rfl

/-- The matrix obtained from `R` by replacing row `i` with all `1`s (`main.tex:332`). -/
def replaceRowOnes [One F] {m : ℕ} (R : Matrix (Fin m) (Fin m) F) (i : Fin m) :
    Matrix (Fin m) (Fin m) F :=
  Matrix.of fun r c ↦ if r = i then 1 else R r c

/-- The matrix obtained from `R` by replacing column `j` with all `1`s (`main.tex:332`). -/
def replaceColOnes [One F] {m : ℕ} (R : Matrix (Fin m) (Fin m) F) (j : Fin m) :
    Matrix (Fin m) (Fin m) F :=
  Matrix.of fun r c ↦ if c = j then 1 else R r c

/-- The matrix obtained from `R` by replacing both row `i` and column `j` with all `1`s
(`main.tex:332`). -/
def replaceRowColOnes [One F] {m : ℕ} (R : Matrix (Fin m) (Fin m) F) (i j : Fin m) :
    Matrix (Fin m) (Fin m) F :=
  Matrix.of fun r c ↦ if r = i ∨ c = j then 1 else R r c

/-- The all-ones `m × m` matrix `U` (`main.tex:335`). -/
def allOnesMatrix (m : ℕ) (R : Type*) [One R] : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun _ _ ↦ 1

/-- Entrywise evaluation of `replaceRowOnes`. -/
theorem replaceRowOnes_apply [One F] {m : ℕ} (R : Matrix (Fin m) (Fin m) F) (i r c : Fin m) :
    replaceRowOnes R i r c = if r = i then 1 else R r c := by rfl

/-- Entrywise evaluation of `replaceColOnes`. -/
theorem replaceColOnes_apply [One F] {m : ℕ} (R : Matrix (Fin m) (Fin m) F) (j r c : Fin m) :
    replaceColOnes R j r c = if c = j then 1 else R r c := by rfl

/-- Entrywise evaluation of `replaceRowColOnes`. -/
theorem replaceRowColOnes_apply [One F] {m : ℕ} (R : Matrix (Fin m) (Fin m) F) (i j r c : Fin m) :
    replaceRowColOnes R i j r c = if r = i ∨ c = j then 1 else R r c := by rfl

@[simp]
theorem allOnesMatrix_apply {R : Type*} [One R] {m : ℕ} (r c : Fin m) :
    allOnesMatrix m R r c = 1 := by rfl

/-- The five conditions of **Theorem 3** (`thm:3`, `main.tex:328-337`; set `ℛ_m`, `main.tex:409`)
on an `m × m` matrix `R` over a field `F`. -/
structure SatisfiesRepConditions [Field F] {m : ℕ} (R : Matrix (Fin m) (Fin m) F) : Prop where
  /-- Condition 1: `R` is an MDS matrix. -/
  isMDS : IsMDSMatrix R
  /-- Condition 2a: replacing any row `i` of `R` with all `1`s is nonsingular. -/
  det_replaceRowOnes_ne_zero : ∀ i : Fin m, (replaceRowOnes R i).det ≠ 0
  /-- Condition 2b: replacing any column `j` of `R` with all `1`s is nonsingular. -/
  det_replaceColOnes_ne_zero : ∀ j : Fin m, (replaceColOnes R j).det ≠ 0
  /-- Condition 2c: replacing any row `i` and column `j` of `R` with all `1`s is nonsingular. -/
  det_replaceRowColOnes_ne_zero : ∀ i j : Fin m, (replaceRowColOnes R i j).det ≠ 0
  /-- Condition 3: no entry of `R` equals `1`. -/
  entry_ne_one : ∀ i j : Fin m, R i j ≠ 1
  /-- Condition 4a: entries within each row of `R` are pairwise distinct. -/
  row_injective : ∀ i : Fin m, Function.Injective (fun j : Fin m ↦ R i j)
  /-- Condition 4b: entries within each column of `R` are pairwise distinct. -/
  col_injective : ∀ j : Fin m, Function.Injective (fun i : Fin m ↦ R i j)
  /-- Condition 5: `R - U` is nonsingular, where `U` is the all-ones matrix. -/
  det_sub_allOnes_ne_zero : (R - allOnesMatrix m F).det ≠ 0

end RepresentativeForm

end Papers.arxiv_2403_10372
