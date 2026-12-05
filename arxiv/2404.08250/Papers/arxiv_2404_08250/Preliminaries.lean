module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Kumar, P. R. Mishra, Susanta
   Samanta, Atul Gaur, "A Systematic Construction Approach for All $4\times 4$ Involutory MDS
   Matrices", arXiv:2404.08250, https://arxiv.org/abs/2404.08250, DOI:
   https://doi.org/10.1007/s12190-024-02142-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import PaperLib.InformationTheory.Coding.SingletonBound

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Preliminaries for $4 \times 4$ Involutory MDS Matrices (`arXiv:2404.08250`, Section 2)

This module formalizes Section 2 ("Mathematical Preliminaries") of Yogesh Kumar, P. R. Mishra,
Susanta Samanta, and Atul Gaur, *A Systematic Construction Approach for All $4 \times 4$ Involutory
MDS Matrices* (`arXiv:2404.08250`), together with the $2n \times 2n$ block-matrix infrastructure
used in Sections 3–5.

## Main definitions

* `Papers.arxiv_2404_08250.IsMDSMatrix`: Definition 1 (`main.tex:115-117`), a square matrix `M`
  whose systematic generator `[I | M]` generates an MDS linear code (`TauCeti.IsMDS`).
* `Papers.arxiv_2404_08250.IsInvolutory`: Definition 2 (`main.tex:127-129`), a square matrix
  satisfying `M ^ 2 = 1`.
* `Papers.arxiv_2404_08250.finTwoEquiv`, `Papers.arxiv_2404_08250.blockMatrix`,
  `Papers.arxiv_2404_08250.toBlock₁₁`, `toBlock₁₂`, `toBlock₂₁`, `toBlock₂₂`: canonical
  $2 \times 2$ block decomposition of `Matrix (Fin (2 * n)) (Fin (2 * n)) R`.
* `Papers.arxiv_2404_08250.InBlockNonsing`: the class $\mathcal{L}_{2n}$ (`main.tex:102-107`)
  of $2n \times 2n$ matrices whose four $n \times n$ blocks are all nonsingular.

## Main results

* `Papers.arxiv_2404_08250.theorem_1`: Theorem 1 (`\label{thm:1}`, `main.tex:111-113`),
  characterizing MDS systematic codes `[I | M]` via nonsingularity of all square submatrices of
  `M` of order `1 ≤ i ≤ min k (n - k)` (connecting `TauCeti.IsMDS` and
  `CslibFrontier`'s `Matrix.IsTotallyRegular`).
* `Papers.arxiv_2404_08250.fact_1`: Fact 1 (`main.tex:121-123`), equivalence of `IsMDSMatrix M`,
  `M.IsTotallyRegular`, and nonsingularity of every square submatrix of `M`.
* `Papers.arxiv_2404_08250.lemma_1`: Lemma 1 (`\label{lem:1}`, `main.tex:137-139`), invariance of
  involutory MDS matrices under diagonal similarity `D⁻¹ * M * D`, supported by the entrywise
  conjugation formula `Papers.arxiv_2404_08250.inv_diagonal_mul_mul_diagonal_apply`.
-/

public section

namespace Papers.arxiv_2404_08250

open TauCeti
open scoped Matrix

/-! ### Diagonal matrices and basic determinants -/

section Diagonal

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

/-- Over a field, a diagonal matrix is nonsingular (`IsUnit`) if and only if every diagonal entry
is nonzero (`main.tex:100`). -/
theorem isUnit_diagonal_iff (d : ι → F) :
    IsUnit (Matrix.diagonal d) ↔ ∀ i, d i ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies]

/-- The inverse of a nonsingular diagonal matrix over a field is the diagonal matrix of entrywise
inverses. -/
theorem inv_diagonal_eq {d : ι → F} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  exact mul_inv_cancel₀ (hd i)

/-- Entrywise formula for diagonal similarity `D⁻¹ * M * D`. -/
theorem inv_diagonal_mul_mul_diagonal_apply {d : ι → F} (hd : ∀ i, d i ≠ 0)
    (M : Matrix ι ι F) (i j : ι) :
    ((Matrix.diagonal d)⁻¹ * M * Matrix.diagonal d) i j = (d i)⁻¹ * M i j * d j := by
  rw [inv_diagonal_eq hd, Matrix.mul_diagonal, Matrix.diagonal_mul]

end Diagonal

/-! ### Systematic MDS criterion (Theorem 1), Definition 1, Fact 1, Definition 2, Lemma 1 -/

section MDSAndInvolutory

variable {F : Type*} [Field F]

private lemma isUnit_iff_mulVec_eq_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : Matrix σ σ F) : IsUnit M ↔ ∀ v : σ → F, M *ᵥ v = 0 → v = 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  exact ⟨fun h v hv ↦ by_contra fun hv0 ↦ h ⟨v, hv0, hv⟩, fun h ⟨v, hv0, hv⟩ ↦ hv0 (h v hv)⟩

private lemma isUnit_iff_vecMul_eq_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : Matrix σ σ F) : IsUnit M ↔ ∀ w : σ → F, w ᵥ* M = 0 → w = 0 := by
  rw [← Matrix.isUnit_transpose, isUnit_iff_mulVec_eq_zero]
  simp only [Matrix.mulVec_transpose]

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

private lemma ker_one_fromCols_compl_iff {ρ τ : Type*} [Fintype ρ]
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

/-- Right-multiplying a totally regular matrix by a nonsingular diagonal matrix preserves total
regularity. -/
theorem isTotallyRegular_mul_diagonal {m n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix m n F} (hA : A.IsTotallyRegular) {d : n → F} (hd : ∀ j, d j ≠ 0) :
    (A * Matrix.diagonal d).IsTotallyRegular := fun s f g hf hg ↦ by
  have hsub : (A * Matrix.diagonal d).submatrix f g = A.submatrix f g * Matrix.diagonal (d ∘ g) :=
    Matrix.ext fun _ _ ↦ by simp [Matrix.mul_diagonal]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (hA s f g hf hg)
    (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hd (g v))

/-- Left-multiplying a totally regular matrix by a nonsingular diagonal matrix preserves total
regularity. -/
theorem isTotallyRegular_diagonal_mul {m n : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m n F} (hA : A.IsTotallyRegular) {c : m → F} (hc : ∀ i, c i ≠ 0) :
    (Matrix.diagonal c * A).IsTotallyRegular := by
  rw [← Matrix.transpose_isTotallyRegular_iff, Matrix.transpose_mul, Matrix.diagonal_transpose]
  exact isTotallyRegular_mul_diagonal hA.transpose hc

/-- Systematic MDS criterion: for finite index types `ρ` and `τ` and a parity matrix
`P : Matrix ρ τ F`, the systematic code generated by `[1 | P]` is MDS if and only if `ρ` is
nonempty and `P` is totally regular (`CslibFrontier`'s `Matrix.IsTotallyRegular`). -/
theorem isMDS_generatedBy_one_fromCols_iff [DecidableEq F] {ρ τ : Type*}
    [Fintype ρ] [Fintype τ] [DecidableEq ρ] (P : Matrix ρ τ F) :
    IsMDS (Matrix.fromCols (1 : Matrix ρ ρ F) P).generatedBy ↔
      Nonempty ρ ∧ P.IsTotallyRegular := by
  classical
  rcases isEmpty_or_nonempty ρ with hEmpty | hNe
  · have hbot : (Matrix.fromCols (1 : Matrix ρ ρ F) P).generatedBy = ⊥ := eq_bot_iff.mpr
      fun x hx ↦ by
        obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
        simp [Subsingleton.elim a 0]
    rw [hbot]
    exact ⟨fun h ↦ (not_isMDS_bot h).elim, fun ⟨hne, _⟩ ↦ (hEmpty.false hne.some).elim⟩
  · rw [and_iff_right hNe]
    set G := Matrix.fromCols (1 : Matrix ρ ρ F) P
    have hli : LinearIndependent F G.row := by
      rw [Fintype.linearIndependent_iff]
      intro a ha i
      have hi := congrFun ha (Sum.inl i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, G,
        Matrix.row_apply, Matrix.fromCols_apply_inl, Matrix.one_apply] at hi
      simpa using hi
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
      rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, isUnit_iff_vecMul_eq_zero]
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
          have hunit : IsUnit (P.submatrix (Subtype.val ∘ e) (Subtype.val : s₂ → τ)) :=
            (Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit
          have hze0 : (z ∘ e) ᵥ* P.submatrix (Subtype.val ∘ e) (Subtype.val : s₂ → τ) = 0 :=
            funext fun j ↦ (e.sum_comp (fun x : A ↦ z x * P x.1 j.1)).trans (congrFun hz j)
          have hze := (isUnit_iff_vecMul_eq_zero _).mp hunit (z ∘ e) hze0
          exact funext fun x ↦ by simpa using congrFun hze (e.symm x)
      have hkerW := (ker_one_fromCols_compl_iff P A s₂).mpr hkerA
      rw [hinfo_iff s hs]
      exact fun w h1 h2 ↦ hkerW w (fun i hi ↦ h1 i (not_not.mp hi)) h2

/-- **Theorem 1** (`\label{thm:1}`, `main.tex:111-113`, MacWilliams–Sloane [FJ77, p. 321]):
for `1 ≤ k`, the systematic `[n, k]` linear code generated by `G = [I_k | M]`
(`M : Matrix (Fin k) (Fin (n - k)) F`) is MDS if and only if every `i × i` square submatrix of
`M` (for `1 ≤ i ≤ min k (n - k)`) is nonsingular. -/
theorem theorem_1 [DecidableEq F] {n k : ℕ} (hk : 1 ≤ k)
    (M : Matrix (Fin k) (Fin (n - k)) F) :
    TauCeti.IsMDS (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) M).generatedBy ↔
      ∀ i : ℕ, 1 ≤ i → i ≤ min k (n - k) →
        ∀ (f : Fin i → Fin k) (g : Fin i → Fin (n - k)),
          Function.Injective f → Function.Injective g → (M.submatrix f g).det ≠ 0 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [isMDS_generatedBy_one_fromCols_iff, and_iff_right ‹Nonempty (Fin k)›]
  constructor
  · intro h i _ _ f g hf hg
    exact h i f g hf hg
  · intro h i f g hf hg
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · have hik : i ≤ k := by
        simpa using Fintype.card_le_of_injective f hf
      have hink : i ≤ n - k := by
        simpa using Fintype.card_le_of_injective g hg
      exact h i hi (le_min hik hink) f g hf hg

/-- **Definition 1** (`main.tex:115-117`): a square matrix `M : Matrix ι ι F` is an **MDS matrix**
if `[I | M]` is a generator matrix of an MDS linear code. -/
def IsMDSMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F) : Prop :=
  let _ := Classical.decEq F
  TauCeti.IsMDS (Matrix.fromCols (1 : Matrix ι ι F) M).generatedBy

/-- Characterization of `IsMDSMatrix` with an explicit `[DecidableEq F]` instance. -/
theorem isMDSMatrix_iff_isMDS_generatedBy {ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq F] (M : Matrix ι ι F) :
    IsMDSMatrix M ↔ TauCeti.IsMDS (Matrix.fromCols (1 : Matrix ι ι F) M).generatedBy := by
  unfold IsMDSMatrix
  congr!

/-- Characterization of `IsMDSMatrix` in terms of `Nonempty ι` and `CslibFrontier`'s
`Matrix.IsTotallyRegular`. -/
theorem isMDSMatrix_iff_nonempty_and_isTotallyRegular {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι F) :
    IsMDSMatrix M ↔ Nonempty ι ∧ M.IsTotallyRegular := by
  classical
  rw [isMDSMatrix_iff_isMDS_generatedBy, isMDS_generatedBy_one_fromCols_iff]

/-- **Fact 1** (`main.tex:121-123`, `CslibFrontier` totally-regular form): for a nonempty index
type `ι`, `M` is an MDS matrix if and only if `M.IsTotallyRegular`. -/
theorem isMDSMatrix_iff_isTotallyRegular {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι F) :
    IsMDSMatrix M ↔ M.IsTotallyRegular := by
  rw [isMDSMatrix_iff_nonempty_and_isTotallyRegular, and_iff_right ‹Nonempty ι›]

/-- **Fact 1** (`main.tex:121-123`): a square matrix `M` of positive order (`[Nonempty ι]`) is an
MDS matrix if and only if every square submatrix of `M` is nonsingular. -/
theorem fact_1 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (M : Matrix ι ι F) :
    IsMDSMatrix M ↔
      ∀ (s : ℕ) (f g : Fin s → ι),
        Function.Injective f → Function.Injective g → (M.submatrix f g).det ≠ 0 :=
  isMDSMatrix_iff_isTotallyRegular M

/-- Every MDS matrix is totally regular (`CslibFrontier`). -/
theorem IsMDSMatrix.isTotallyRegular {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι F}
    (hM : IsMDSMatrix M) : M.IsTotallyRegular :=
  ((isMDSMatrix_iff_nonempty_and_isTotallyRegular M).mp hM).2

/-- Every MDS matrix has nonempty index type. -/
theorem IsMDSMatrix.nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι F}
    (hM : IsMDSMatrix M) : Nonempty ι :=
  ((isMDSMatrix_iff_nonempty_and_isTotallyRegular M).mp hM).1

/-- Every entry of an MDS matrix is nonzero. -/
theorem IsMDSMatrix.entry_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι F}
    (hM : IsMDSMatrix M) (i j : ι) : M i j ≠ 0 :=
  hM.isTotallyRegular.apply_ne_zero i j

/-- Every square submatrix of an MDS matrix along injective maps is nonsingular. -/
theorem IsMDSMatrix.det_submatrix_ne_zero {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] {M : Matrix ι ι F} (hM : IsMDSMatrix M)
    {f g : σ → ι} (hf : Function.Injective f) (hg : Function.Injective g) :
    (M.submatrix f g).det ≠ 0 :=
  (Matrix.isTotallyRegular_iff_fintype M).mp hM.isTotallyRegular σ f g hf hg

/-- Every square submatrix of an MDS matrix along injective maps is invertible (`IsUnit`). -/
theorem IsMDSMatrix.isUnit_submatrix {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] {M : Matrix ι ι F} (hM : IsMDSMatrix M)
    {f g : σ → ι} (hf : Function.Injective f) (hg : Function.Injective g) :
    IsUnit (M.submatrix f g) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (hM.det_submatrix_ne_zero hf hg).isUnit

/-- Every MDS matrix is nonsingular (`IsUnit`). -/
theorem IsMDSMatrix.isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι F}
    (hM : IsMDSMatrix M) : IsUnit M := by
  simpa using hM.isUnit_submatrix Function.injective_id Function.injective_id

/-- Reindexing an MDS matrix along equivalences preserves the MDS property. -/
theorem isMDSMatrix_reindex_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι ι F) (e₁ e₂ : ι ≃ κ) :
    IsMDSMatrix (M.reindex e₁ e₂) ↔ IsMDSMatrix M := by
  rw [isMDSMatrix_iff_nonempty_and_isTotallyRegular, isMDSMatrix_iff_nonempty_and_isTotallyRegular,
    Matrix.reindex_isTotallyRegular, e₁.nonempty_congr]

/-- **Definition 2** (`main.tex:127-129`): a square matrix `M` is **involutory** if `M ^ 2 = 1`. -/
def IsInvolutory {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (M : Matrix ι ι R) : Prop :=
  M ^ 2 = 1

/-- Semantic characterization of `IsInvolutory` as `M ^ 2 = 1`. -/
theorem isInvolutory_iff {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (M : Matrix ι ι R) :
    IsInvolutory M ↔ M ^ 2 = 1 := Iff.rfl

/-- Equivalent multiplicative form `M * M = 1` of `IsInvolutory`. -/
theorem isInvolutory_iff_mul_self {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (M : Matrix ι ι R) :
    IsInvolutory M ↔ M * M = 1 := by
  rw [IsInvolutory, sq]

/-- An involutory matrix is invertible (`IsUnit`). -/
theorem IsInvolutory.isUnit {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    {M : Matrix ι ι R} (hM : IsInvolutory M) : IsUnit M := by
  have hmul : M * M = 1 := (isInvolutory_iff_mul_self M).mp hM
  exact ⟨⟨M, M, hmul, hmul⟩, rfl⟩

/-- An involutory matrix over a commutative ring is self-invertible (`M⁻¹ = M`). -/
theorem IsInvolutory.inv_eq_self {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {M : Matrix ι ι R} (hM : IsInvolutory M) : M⁻¹ = M :=
  Matrix.inv_eq_right_inv ((isInvolutory_iff_mul_self M).mp hM)

/-- Over a commutative ring, `M` is involutory if and only if it is nonsingular and equals its own
inverse (`main.tex:127-129`). -/
theorem isInvolutory_iff_isUnit_and_inv_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) :
    IsInvolutory M ↔ IsUnit M ∧ M⁻¹ = M := by
  refine ⟨fun h ↦ ⟨h.isUnit, h.inv_eq_self⟩, fun ⟨hu, hinv⟩ ↦ ?_⟩
  rw [isInvolutory_iff_mul_self]
  calc
    M * M = M * M⁻¹ := by rw [hinv]
    _ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hu)

/-- Over a field of characteristic 2, every involutory matrix has determinant `1`. -/
theorem IsInvolutory.det_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] [CharP F 2]
    {M : Matrix ι ι F} (hM : IsInvolutory M) : M.det = 1 := by
  have hsq : M.det ^ 2 = 1 ^ 2 := by
    rw [one_pow, sq, ← Matrix.det_mul, (isInvolutory_iff_mul_self M).mp hM, Matrix.det_one]
  exact CharTwo.sq_inj.mp hsq

/-- Over a field of characteristic 2, every involutory matrix equals its own adjugate. -/
theorem IsInvolutory.adjugate_eq_self {ι : Type*} [Fintype ι] [DecidableEq ι] [CharP F 2]
    {M : Matrix ι ι F} (hM : IsInvolutory M) : M.adjugate = M := by
  have hmul := Matrix.mul_adjugate M
  rw [hM.det_eq_one, one_smul] at hmul
  calc
    M.adjugate = 1 * M.adjugate := (Matrix.one_mul _).symm
    _ = (M * M) * M.adjugate := by rw [(isInvolutory_iff_mul_self M).mp hM]
    _ = M * (M * M.adjugate) := Matrix.mul_assoc M M M.adjugate
    _ = M * 1 := by rw [hmul]
    _ = M := Matrix.mul_one M

/-- Conjugation by any invertible matrix preserves `IsInvolutory`. -/
theorem IsInvolutory.conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M P : Matrix ι ι F} (hM : IsInvolutory M) (hP : IsUnit P) :
    IsInvolutory (P⁻¹ * M * P) := by
  have hPP : P * P⁻¹ = 1 :=
    Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
  have hP'P : P⁻¹ * P = 1 :=
    Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
  rw [isInvolutory_iff_mul_self] at hM ⊢
  calc
    (P⁻¹ * M * P) * (P⁻¹ * M * P) = P⁻¹ * M * (P * P⁻¹) * M * P := by simp only [Matrix.mul_assoc]
    _ = P⁻¹ * (M * M) * P := by rw [hPP, Matrix.mul_one, ← Matrix.mul_assoc P⁻¹ M M]
    _ = P⁻¹ * P := by rw [hM, Matrix.mul_one]
    _ = 1 := hP'P

/-- Diagonal-vector specialization of Lemma 1. -/
theorem lemma_1_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι F} (hInv : IsInvolutory M) (hMDS : IsMDSMatrix M)
    {d : ι → F} (hd : ∀ i, d i ≠ 0) :
    IsInvolutory ((Matrix.diagonal d)⁻¹ * M * Matrix.diagonal d) ∧
      IsMDSMatrix ((Matrix.diagonal d)⁻¹ * M * Matrix.diagonal d) := by
  refine ⟨hInv.conj ((isUnit_diagonal_iff d).mpr hd), ?_⟩
  rw [isMDSMatrix_iff_nonempty_and_isTotallyRegular]
  refine ⟨hMDS.nonempty, ?_⟩
  rw [inv_diagonal_eq hd]
  exact isTotallyRegular_mul_diagonal
    (isTotallyRegular_diagonal_mul hMDS.isTotallyRegular (fun i ↦ inv_ne_zero (hd i))) hd

/-- **Lemma 1** (`\label{lem:1}`, `main.tex:137-139`, [GR15, Theorem 4.7]):
if `M` is an involutory MDS matrix and `D` is any nonsingular diagonal matrix, then `D⁻¹ * M * D`
is also an involutory MDS matrix. -/
theorem lemma_1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M D : Matrix ι ι F} (hInv : IsInvolutory M) (hMDS : IsMDSMatrix M)
    (hDiag : D.IsDiag) (hUnit : IsUnit D) :
    IsInvolutory (D⁻¹ * M * D) ∧ IsMDSMatrix (D⁻¹ * M * D) := by
  have hD_eq : Matrix.diagonal D.diag = D := hDiag.diagonal_diag
  have hd : ∀ i, D.diag i ≠ 0 := by
    rw [← isUnit_diagonal_iff, hD_eq]
    exact hUnit
  rw [← hD_eq]
  exact lemma_1_diagonal hInv hMDS hd

end MDSAndInvolutory

/-! ### $2n \times 2n$ block-matrix infrastructure and the class $\mathcal{L}_{2n}$ -/

section BlockMatrix

/-- Canonical order-preserving equivalence `Fin n ⊕ Fin n ≃ Fin (2 * n)` sending `inl i ↦ i` and
`inr j ↦ n + j`. -/
def finTwoEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

@[simp]
theorem finTwoEquiv_inl (n : ℕ) (i : Fin n) :
    (finTwoEquiv n (Sum.inl i) : ℕ) = i := by
  simp [finTwoEquiv]

@[simp]
theorem finTwoEquiv_inr (n : ℕ) (i : Fin n) :
    (finTwoEquiv n (Sum.inr i) : ℕ) = n + i := by
  simp [finTwoEquiv, Nat.add_comm]

/-- Assemble four `n × n` blocks into a `(2 * n) × (2 * n)` matrix. -/
def blockMatrix {n : ℕ} {α : Type*} (A B C D : Matrix (Fin n) (Fin n) α) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) α :=
  (Matrix.fromBlocks A B C D).reindex (finTwoEquiv n) (finTwoEquiv n)

/-- Top-left `n × n` block of a `(2 * n) × (2 * n)` matrix. -/
def toBlock₁₁ {n : ℕ} {α : Type*} (M : Matrix (Fin (2 * n)) (Fin (2 * n)) α) :
    Matrix (Fin n) (Fin n) α :=
  (M.reindex (finTwoEquiv n).symm (finTwoEquiv n).symm).toBlocks₁₁

/-- Top-right `n × n` block of a `(2 * n) × (2 * n)` matrix. -/
def toBlock₁₂ {n : ℕ} {α : Type*} (M : Matrix (Fin (2 * n)) (Fin (2 * n)) α) :
    Matrix (Fin n) (Fin n) α :=
  (M.reindex (finTwoEquiv n).symm (finTwoEquiv n).symm).toBlocks₁₂

/-- Bottom-left `n × n` block of a `(2 * n) × (2 * n)` matrix. -/
def toBlock₂₁ {n : ℕ} {α : Type*} (M : Matrix (Fin (2 * n)) (Fin (2 * n)) α) :
    Matrix (Fin n) (Fin n) α :=
  (M.reindex (finTwoEquiv n).symm (finTwoEquiv n).symm).toBlocks₂₁

/-- Bottom-right `n × n` block of a `(2 * n) × (2 * n)` matrix. -/
def toBlock₂₂ {n : ℕ} {α : Type*} (M : Matrix (Fin (2 * n)) (Fin (2 * n)) α) :
    Matrix (Fin n) (Fin n) α :=
  (M.reindex (finTwoEquiv n).symm (finTwoEquiv n).symm).toBlocks₂₂

@[simp]
theorem toBlock₁₁_apply {n : ℕ} {α : Type*} (M : Matrix (Fin (2 * n)) (Fin (2 * n)) α)
    (i j : Fin n) :
    toBlock₁₁ M i j = M (finTwoEquiv n (Sum.inl i)) (finTwoEquiv n (Sum.inl j)) := by
  simp only [toBlock₁₁, Matrix.reindex_apply]
  rfl

@[simp]
theorem toBlock₁₂_apply {n : ℕ} {α : Type*} (M : Matrix (Fin (2 * n)) (Fin (2 * n)) α)
    (i j : Fin n) :
    toBlock₁₂ M i j = M (finTwoEquiv n (Sum.inl i)) (finTwoEquiv n (Sum.inr j)) := by
  simp only [toBlock₁₂, Matrix.reindex_apply]
  rfl

@[simp]
theorem toBlock₂₁_apply {n : ℕ} {α : Type*} (M : Matrix (Fin (2 * n)) (Fin (2 * n)) α)
    (i j : Fin n) :
    toBlock₂₁ M i j = M (finTwoEquiv n (Sum.inr i)) (finTwoEquiv n (Sum.inl j)) := by
  simp only [toBlock₂₁, Matrix.reindex_apply]
  rfl

@[simp]
theorem toBlock₂₂_apply {n : ℕ} {α : Type*} (M : Matrix (Fin (2 * n)) (Fin (2 * n)) α)
    (i j : Fin n) :
    toBlock₂₂ M i j = M (finTwoEquiv n (Sum.inr i)) (finTwoEquiv n (Sum.inr j)) := by
  simp only [toBlock₂₂, Matrix.reindex_apply]
  rfl

@[simp]
theorem toBlock₁₁_blockMatrix {n : ℕ} {α : Type*} (A B C D : Matrix (Fin n) (Fin n) α) :
    toBlock₁₁ (blockMatrix A B C D) = A := by
  ext i j
  simp [toBlock₁₁, blockMatrix]

@[simp]
theorem toBlock₁₂_blockMatrix {n : ℕ} {α : Type*} (A B C D : Matrix (Fin n) (Fin n) α) :
    toBlock₁₂ (blockMatrix A B C D) = B := by
  ext i j
  simp [toBlock₁₂, blockMatrix]

@[simp]
theorem toBlock₂₁_blockMatrix {n : ℕ} {α : Type*} (A B C D : Matrix (Fin n) (Fin n) α) :
    toBlock₂₁ (blockMatrix A B C D) = C := by
  ext i j
  simp [toBlock₂₁, blockMatrix]

@[simp]
theorem toBlock₂₂_blockMatrix {n : ℕ} {α : Type*} (A B C D : Matrix (Fin n) (Fin n) α) :
    toBlock₂₂ (blockMatrix A B C D) = D := by
  ext i j
  simp [toBlock₂₂, blockMatrix]

/-- Reassembling the four blocks of `M` recovers `M`. -/
theorem blockMatrix_toBlocks {n : ℕ} {α : Type*} (M : Matrix (Fin (2 * n)) (Fin (2 * n)) α) :
    blockMatrix (toBlock₁₁ M) (toBlock₁₂ M) (toBlock₂₁ M) (toBlock₂₂ M) = M := by
  simp [blockMatrix, toBlock₁₁, toBlock₁₂, toBlock₂₁, toBlock₂₂, Matrix.fromBlocks_toBlocks]

/-- Two `blockMatrix` matrices are equal if and only if their four blocks agree. -/
theorem blockMatrix_inj {n : ℕ} {α : Type*} {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin n) (Fin n) α} :
    blockMatrix A₁ B₁ C₁ D₁ = blockMatrix A₂ B₂ C₂ D₂ ↔
      A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ ∧ D₁ = D₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using congrArg toBlock₁₁ h
    · simpa using congrArg toBlock₁₂ h
    · simpa using congrArg toBlock₂₁ h
    · simpa using congrArg toBlock₂₂ h
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

@[simp]
theorem blockMatrix_zero {n : ℕ} {α : Type*} [Zero α] :
    blockMatrix (0 : Matrix (Fin n) (Fin n) α) 0 0 0 = 0 := by
  simp [blockMatrix, Matrix.fromBlocks_zero]

@[simp]
theorem blockMatrix_one {n : ℕ} {α : Type*} [Zero α] [One α] :
    blockMatrix (1 : Matrix (Fin n) (Fin n) α) 0 0 1 = 1 := by
  simp [blockMatrix, Matrix.fromBlocks_one]

@[simp]
theorem blockMatrix_add {n : ℕ} {α : Type*} [Add α]
    (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin n) (Fin n) α) :
    blockMatrix A₁ B₁ C₁ D₁ + blockMatrix A₂ B₂ C₂ D₂ =
      blockMatrix (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  rw [blockMatrix, blockMatrix, blockMatrix, ← Matrix.fromBlocks_add]
  rfl

@[simp]
theorem blockMatrix_mul {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin n) (Fin n) R) :
    blockMatrix A₁ B₁ C₁ D₁ * blockMatrix A₂ B₂ C₂ D₂ =
      blockMatrix (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  rw [blockMatrix, blockMatrix, blockMatrix, ← Matrix.fromBlocks_multiply]
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (finTwoEquiv n).symm.sum_comp (fun k ↦
    Matrix.fromBlocks A₁ B₁ C₁ D₁ ((finTwoEquiv n).symm i) k *
      Matrix.fromBlocks A₂ B₂ C₂ D₂ k ((finTwoEquiv n).symm j))

/-- Block form of a diagonal matrix on `Fin (2 * n)`. -/
theorem blockMatrix_diagonal {n : ℕ} {α : Type*} [Zero α] (d₁ d₂ : Fin n → α) :
    blockMatrix (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂) =
      Matrix.diagonal (Sum.elim d₁ d₂ ∘ (finTwoEquiv n).symm) := by
  simp only [blockMatrix]
  rw [Matrix.fromBlocks_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  · simp [Matrix.reindex_apply, Matrix.submatrix_apply, h, (finTwoEquiv n).symm.injective.ne h]

/-- Reindex expansion of `blockMatrix` in terms of `Matrix.fromBlocks`. -/
theorem blockMatrix_eq_reindex_fromBlocks {n : ℕ} {α : Type*}
    (A B C D : Matrix (Fin n) (Fin n) α) :
    blockMatrix A B C D = (Matrix.fromBlocks A B C D).reindex (finTwoEquiv n) (finTwoEquiv n) := by
  rfl

/-- Top-left block of a sum. -/
@[simp]
theorem toBlock₁₁_add {n : ℕ} {α : Type*} [Add α] (M N : Matrix (Fin (2 * n)) (Fin (2 * n)) α) :
    toBlock₁₁ (M + N) = toBlock₁₁ M + toBlock₁₁ N := by
  ext i j; simp [toBlock₁₁_apply]

/-- Top-right block of a sum. -/
@[simp]
theorem toBlock₁₂_add {n : ℕ} {α : Type*} [Add α] (M N : Matrix (Fin (2 * n)) (Fin (2 * n)) α) :
    toBlock₁₂ (M + N) = toBlock₁₂ M + toBlock₁₂ N := by
  ext i j; simp [toBlock₁₂_apply]

/-- Bottom-left block of a sum. -/
@[simp]
theorem toBlock₂₁_add {n : ℕ} {α : Type*} [Add α] (M N : Matrix (Fin (2 * n)) (Fin (2 * n)) α) :
    toBlock₂₁ (M + N) = toBlock₂₁ M + toBlock₂₁ N := by
  ext i j; simp [toBlock₂₁_apply]

/-- Bottom-right block of a sum. -/
@[simp]
theorem toBlock₂₂_add {n : ℕ} {α : Type*} [Add α] (M N : Matrix (Fin (2 * n)) (Fin (2 * n)) α) :
    toBlock₂₂ (M + N) = toBlock₂₂ M + toBlock₂₂ N := by
  ext i j; simp [toBlock₂₂_apply]

/-- Top-right block of the identity matrix is `0`. -/
@[simp]
theorem toBlock₁₂_one {n : ℕ} {α : Type*} [Zero α] [One α] :
    toBlock₁₂ (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) α) = 0 := by
  rw [← blockMatrix_one, toBlock₁₂_blockMatrix]

/-- Bottom-left block of the identity matrix is `0`. -/
@[simp]
theorem toBlock₂₁_one {n : ℕ} {α : Type*} [Zero α] [One α] :
    toBlock₂₁ (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) α) = 0 := by
  rw [← blockMatrix_one, toBlock₂₁_blockMatrix]

/-- Action of `blockMatrix` on a split column vector. -/
theorem blockMatrix_mulVec {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A B C D : Matrix (Fin n) (Fin n) R) (u v : Fin n → R) :
    blockMatrix A B C D *ᵥ (Sum.elim u v ∘ (finTwoEquiv n).symm) =
      Sum.elim (A *ᵥ u + B *ᵥ v) (C *ᵥ u + D *ᵥ v) ∘ (finTwoEquiv n).symm := by
  rw [blockMatrix_eq_reindex_fromBlocks]
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  rw [(finTwoEquiv n).symm.sum_comp (fun k ↦
    Matrix.fromBlocks A B C D ((finTwoEquiv n).symm i) k * Sum.elim u v k)]
  cases (finTwoEquiv n).symm i <;>
    simp [Fintype.sum_sum_type, Matrix.mulVec, dotProduct]

/-- Action of a split row vector on `blockMatrix`. -/
theorem vecMul_blockMatrix {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A B C D : Matrix (Fin n) (Fin n) R) (u v : Fin n → R) :
    (Sum.elim u v ∘ (finTwoEquiv n).symm) ᵥ* blockMatrix A B C D =
      Sum.elim (u ᵥ* A + v ᵥ* C) (u ᵥ* B + v ᵥ* D) ∘ (finTwoEquiv n).symm := by
  rw [blockMatrix_eq_reindex_fromBlocks]
  ext j
  simp only [Matrix.vecMul, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  rw [(finTwoEquiv n).symm.sum_comp (fun k ↦
    Sum.elim u v k * Matrix.fromBlocks A B C D k ((finTwoEquiv n).symm j))]
  cases (finTwoEquiv n).symm j <;>
    simp [Fintype.sum_sum_type, Matrix.vecMul, dotProduct]

/-- The class $\mathcal{L}_{2n}$ (`main.tex:102-107`, footnote `main.tex:175-180`):
a `(2 * n) × (2 * n)` matrix lies in $\mathcal{L}_{2n}$ if all four of its `n × n` blocks are
nonsingular (`IsUnit`). -/
def InBlockNonsing {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : Prop :=
  IsUnit (toBlock₁₁ M) ∧ IsUnit (toBlock₁₂ M) ∧ IsUnit (toBlock₂₁ M) ∧ IsUnit (toBlock₂₂ M)

/-- The top-left block of a matrix in $\mathcal{L}_{2n}$ is nonsingular. -/
theorem InBlockNonsing.isUnit₁₁ {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (h : InBlockNonsing M) :
    IsUnit (toBlock₁₁ M) := h.1

/-- The top-right block of a matrix in $\mathcal{L}_{2n}$ is nonsingular. -/
theorem InBlockNonsing.isUnit₁₂ {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (h : InBlockNonsing M) :
    IsUnit (toBlock₁₂ M) := h.2.1

/-- The bottom-left block of a matrix in $\mathcal{L}_{2n}$ is nonsingular. -/
theorem InBlockNonsing.isUnit₂₁ {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (h : InBlockNonsing M) :
    IsUnit (toBlock₂₁ M) := h.2.2.1

/-- The bottom-right block of a matrix in $\mathcal{L}_{2n}$ is nonsingular. -/
theorem InBlockNonsing.isUnit₂₂ {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (h : InBlockNonsing M) :
    IsUnit (toBlock₂₂ M) := h.2.2.2

/-- Characterization of `InBlockNonsing` on an explicit `blockMatrix`. -/
theorem inBlockNonsing_blockMatrix {n : ℕ} {R : Type*} [CommRing R]
    (A B C D : Matrix (Fin n) (Fin n) R) :
    InBlockNonsing (blockMatrix A B C D) ↔ IsUnit A ∧ IsUnit B ∧ IsUnit C ∧ IsUnit D := by
  simp [InBlockNonsing]

/-- Every `(2 * n) × (2 * n)` MDS matrix belongs to $\mathcal{L}_{2n}$: all four `n × n` blocks
are square submatrices and therefore nonsingular. -/
theorem IsMDSMatrix.inBlockNonsing {n : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin (2 * n)) (Fin (2 * n)) F} (hM : IsMDSMatrix M) :
    InBlockNonsing M := by
  have hinl : Function.Injective (fun i : Fin n ↦ finTwoEquiv n (Sum.inl i)) :=
    (finTwoEquiv n).injective.comp Sum.inl_injective
  have hinr : Function.Injective (fun i : Fin n ↦ finTwoEquiv n (Sum.inr i)) :=
    (finTwoEquiv n).injective.comp Sum.inr_injective
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hM.isUnit_submatrix hinl hinl
  · exact hM.isUnit_submatrix hinl hinr
  · exact hM.isUnit_submatrix hinr hinl
  · exact hM.isUnit_submatrix hinr hinr

end BlockMatrix

end Papers.arxiv_2404_08250
