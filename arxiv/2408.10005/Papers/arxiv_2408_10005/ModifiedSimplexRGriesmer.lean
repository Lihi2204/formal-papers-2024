module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Pan, Hao Chen, Hongwei Liu, Shengwei
   Liu, "Optimal Few-GHW Linear Codes and Their Subcode Support Weight Distributions",
   arXiv:2408.10005 (v1), https://arxiv.org/abs/2408.10005. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_10005/README.md.
-/

public import Papers.arxiv_2408_10005.ModifiedSimplexGriesmer

import PaperLib.InformationTheory.Coding.GriesmerSums

/-!
# Second Modified Simplex Family and $r$-Griesmer Optimality (Section 3.2, Part 1)

This module formalizes the construction and $r$-GHW / $r$-Griesmer / distance-optimality theory of
Section 3.2 of Xu Pan, Hao Chen, Hongwei Liu, and Shengwei Liu, *"Optimal Few-GHW Linear Codes and
Their Subcode Support Weight Distributions"* (`arXiv:2408.10005v1`):

1. **Generator matrix construction (`\label{de}`)**: defines `ModifiedSimplex2Idx`,
   `modifiedSimplex2IdxEquiv`, `modifiedSimplexGen2`, and `modifiedSimplexCode2` for
   $0 = u_0 < 1 = u_1 < u_2 < \dots < u_s < u_{s+1} = k$ and $2 \le s \le t + 1$, proving block
   length, full row rank, dimension, and the subspace column-counting formula.
2. **Theorem 3.7(b),(c),(e) (`\label{xxd}`)**: proves the exact two-regime $r$-GHW formula for all
   $1 \le r \le k$, the minimum Hamming distance, and that `modifiedSimplexCode2` is simultaneously
   $u_2$-Griesmer, almost Griesmer, and distance-optimal.

Subcode support weight distributions (Theorem 3.7(d)), weight distribution (Theorem 3.7(a)),
Corollary 3.9 (`\label{2}`), and Example 3.10 / Table 2 (`\label{ee124}`, `\label{t23}`) are
proved in `Papers.arxiv_2408_10005.ModifiedSimplexRGriesmerSSWD`.

## Main declarations

* `Papers.arxiv_2408_10005.ModifiedSimplex2Idx`, `modifiedSimplex2IdxEquiv`,
  `modifiedSimplexGen2`, `modifiedSimplexCode2`.
* `Papers.arxiv_2408_10005.colMemSubspaceCount_modifiedSimplexGen2`,
  `card_modifiedSimplex2Idx`, `linearIndependent_row_modifiedSimplexGen2`,
  `finrank_modifiedSimplexCode2`.
* `Papers.arxiv_2408_10005.generalizedHammingWeight_modifiedSimplexCode2`,
  `hammingMinDist_modifiedSimplexCode2`, `isRGriesmerCode_modifiedSimplexCode2`.

## Source correspondence

* `main.tex` (`arXiv:2408.10005v1`), Subsection 3.2, Theorem 3.7.
-/

@[expose] public section

open Finset Function Matrix InformationTheory TauCeti

namespace Papers.arxiv_2408_10005

/-! ### Private arithmetic, coordinate-subspace, and projective counting helpers -/

section Helpers

private lemma u_le_k_mem {u : ℕ → ℕ} {s k a i : ℕ} (hu : ∀ j ≤ s, u j < u (j + 1))
    (huk : u (s + 1) = k) (hi : i ∈ Finset.Icc a s) : u i ≤ k :=
  huk ▸ le_of_lt_succ hu ((Finset.mem_Icc.mp hi).2.trans (Nat.le_succ s)) le_rfl

private lemma u_lt_k_mem {u : ℕ → ℕ} {s k a i : ℕ} (hu : ∀ j ≤ s, u j < u (j + 1))
    (huk : u (s + 1) = k) (hi : i ∈ Finset.Icc a s) : u i < k :=
  huk ▸ lt_of_lt_succ hu (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2) le_rfl

private lemma u_ge_two_mem {u : ℕ → ℕ} {s i : ℕ} (hu : ∀ j ≤ s, u j < u (j + 1))
    (hi : i ∈ Finset.Icc 2 s) : u 2 ≤ u i :=
  le_of_lt_succ hu (Finset.mem_Icc.mp hi).1 ((Finset.mem_Icc.mp hi).2.trans (Nat.le_succ s))

private lemma u_ge_one_mem {u : ℕ → ℕ} {s a i : ℕ} (ha : 1 ≤ a)
    (hu : ∀ j ≤ s, u j < u (j + 1)) (hi : i ∈ Finset.Icc a s) : 1 ≤ u i :=
  le_trans (ha.trans (Finset.mem_Icc.mp hi).1)
    (id_le_of_lt_succ hu ((Finset.mem_Icc.mp hi).2.trans (Nat.le_succ s)))

private lemma pow_sub_pow_sub_div_eq_mul_sum_range {q m r : ℕ} (hq : 2 ≤ q) (hrm : r ≤ m) :
    (q ^ m - q ^ (m - r)) / (q - 1) = q ^ (m - r) * ∑ b ∈ Finset.range r, q ^ b := by
  rw [pow_sub_pow_div_eq_sum_Ico hq (Nat.sub_le m r), Finset.sum_Ico_eq_sum_range,
    Nat.sub_sub_self hrm, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ pow_add q _ b

private lemma mul_pow_sub_one_div_split {q k r : ℕ} (hq : 2 ≤ q) (t : ℕ) :
    t * ((q ^ k - 1) / (q - 1)) =
      t * ((q ^ k - q ^ (k - r)) / (q - 1)) + t * ((q ^ (k - r) - 1) / (q - 1)) := by
  have := pow_sub_one_div_sub_eq hq (Nat.sub_le k r)
  have := pow_sub_one_div_mono hq (Nat.sub_le k r); rw [← mul_add]; congr 1; omega

private lemma sum_Icc_le_mul {s t c : ℕ} (a : ℕ) (hst : s + 1 - a ≤ t)
    (f : ℕ → ℕ) (hf : ∀ i ∈ Finset.Icc a s, f i ≤ c) : (∑ i ∈ Finset.Icc a s, f i) ≤ t * c :=
  (Finset.sum_le_sum hf).trans <| by
    rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; exact Nat.mul_le_mul_right c hst

private lemma sum_Icc_two_pow_sub_one_div_le {q s t m : ℕ} (hq : 2 ≤ q) (hst : s ≤ t + 1)
    (f : ℕ → ℕ) (hf : ∀ i ∈ Finset.Icc 2 s, f i ≤ m) :
    (∑ i ∈ Finset.Icc 2 s, (q ^ f i - 1) / (q - 1)) ≤ t * ((q ^ m - 1) / (q - 1)) :=
  sum_Icc_le_mul 2 (by omega) _ fun i hi ↦ pow_sub_one_div_mono hq (hf i hi)

private lemma sum_Icc_pow_sub_one_div_add {q a s r : ℕ} (hq : 2 ≤ q) (u : ℕ → ℕ) :
    (∑ i ∈ Finset.Icc a s, (q ^ (u i - r) - 1) / (q - 1)) +
      (∑ i ∈ Finset.Icc a s, (q ^ u i - q ^ (u i - r)) / (q - 1)) =
    ∑ i ∈ Finset.Icc a s, (q ^ u i - 1) / (q - 1) := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
    have := pow_sub_one_div_sub_eq hq (Nat.sub_le (u i) r)
    have := pow_sub_one_div_mono hq (Nat.sub_le (u i) r); omega

private lemma colMemSubspaceCount_simplex_filter {F : Type*} [Field F] [Fintype F]
    (k : ℕ) (U W : Submodule F (Fin k → F)) :
    colMemSubspaceCount ((simplexGenMatrix F k).submatrix id
      (Subtype.val : {p : Projectivization F (Fin k → F) // p.rep ∈ U} → _)) W =
      (Fintype.card F ^ Module.finrank F ↥(U ⊓ W) - 1) / (Fintype.card F - 1) := by
  have hcol : ∀ q : {p : Projectivization F (Fin k → F) // p.rep ∈ U},
      ((simplexGenMatrix F k).submatrix id Subtype.val).col q = q.1.rep := fun _ ↦ by ext; rfl
  rw [← colMemSubspaceCount_simplexGenMatrix k (U ⊓ W), colMemSubspaceCount_def,
    colMemSubspaceCount_def]
  exact Nat.card_congr
    { toFun := fun p ↦ ⟨p.1.1, by
        rw [col_simplexGenMatrix, Submodule.mem_inf]
        exact ⟨p.1.2, hcol p.1 ▸ p.2⟩⟩
      invFun := fun p ↦ ⟨⟨p.1, (Submodule.mem_inf.mp (col_simplexGenMatrix F k p.1 ▸ p.2)).1⟩, by
        rw [hcol]
        exact (Submodule.mem_inf.mp (col_simplexGenMatrix F k p.1 ▸ p.2)).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma colMemSubspaceCount_simplex_filter_compl {F : Type*} [Field F] [Fintype F]
    (k : ℕ) (U W : Submodule F (Fin k → F)) :
    colMemSubspaceCount ((simplexGenMatrix F k).submatrix id
      (Subtype.val : {p : Projectivization F (Fin k → F) // p.rep ∉ U} → _)) W =
      (Fintype.card F ^ Module.finrank F W - 1) / (Fintype.card F - 1) -
        (Fintype.card F ^ Module.finrank F ↥(U ⊓ W) - 1) / (Fintype.card F - 1) := by
  have hsplit := colMemSubspaceCount_submatrix_subtype_add_compl
    (simplexGenMatrix F k) {p | p.rep ∈ U} W
  change colMemSubspaceCount ((simplexGenMatrix F k).submatrix id
      (Subtype.val : {p : Projectivization F (Fin k → F) // p.rep ∈ U} → _)) W +
    colMemSubspaceCount ((simplexGenMatrix F k).submatrix id
      (Subtype.val : {p : Projectivization F (Fin k → F) // p.rep ∉ U} → _)) W =
    colMemSubspaceCount (simplexGenMatrix F k) W at hsplit
  rw [colMemSubspaceCount_simplex_filter k U W, colMemSubspaceCount_simplexGenMatrix] at hsplit
  omega

end Helpers

/-! ### Second modified simplex construction, parameters, and column counting -/

section ModifiedSimplex2Base

/-- Column index type for the second modified simplex code. -/
def ModifiedSimplex2Idx (F : Type*) [Field F] (u : ℕ → ℕ) (s t k : ℕ) : Type _ :=
  {p : Projectivization F (Fin k → F) // p.rep ∈ coordPrefixSubspace F k (u 1)} ⊕
    ((Σ i : Fin (s - 1), {p : Projectivization F (Fin k → F) //
      p.rep ∉ coordPrefixSubspace F k (u (i.1 + 2))}) ⊕
    (Fin (t + 1 - s) × Projectivization F (Fin k → F)))

/-- Defining equation for `ModifiedSimplex2Idx`. -/
theorem modifiedSimplex2Idx_def (F : Type*) [Field F] (u : ℕ → ℕ) (s t k : ℕ) :
    ModifiedSimplex2Idx F u s t k =
      ({p : Projectivization F (Fin k → F) // p.rep ∈ coordPrefixSubspace F k (u 1)} ⊕
        ((Σ i : Fin (s - 1), {p : Projectivization F (Fin k → F) //
          p.rep ∉ coordPrefixSubspace F k (u (i.1 + 2))}) ⊕
        (Fin (t + 1 - s) × Projectivization F (Fin k → F)))) := rfl

/-- Canonical equivalence unfolding `ModifiedSimplex2Idx F u s t k` into its block components. -/
def modifiedSimplex2IdxEquiv (F : Type*) [Field F] (u : ℕ → ℕ) (s t k : ℕ) :
    ModifiedSimplex2Idx F u s t k ≃
      {p : Projectivization F (Fin k → F) // p.rep ∈ coordPrefixSubspace F k (u 1)} ⊕
        ((Σ i : Fin (s - 1), {p : Projectivization F (Fin k → F) //
          p.rep ∉ coordPrefixSubspace F k (u (i.1 + 2))}) ⊕
        (Fin (t + 1 - s) × Projectivization F (Fin k → F))) := Equiv.refl _

/-- Defining equation for `modifiedSimplex2IdxEquiv`. -/
theorem modifiedSimplex2IdxEquiv_def (F : Type*) [Field F] (u : ℕ → ℕ) (s t k : ℕ) :
    modifiedSimplex2IdxEquiv F u s t k = Equiv.refl _ := rfl

/-- `ModifiedSimplex2Idx F u s t k` is finite over any finite field `F`. -/
noncomputable instance instFintypeModifiedSimplex2Idx (F : Type*) [Field F] [Fintype F]
    (u : ℕ → ℕ) (s t k : ℕ) : Fintype (ModifiedSimplex2Idx F u s t k) := by
  rw [modifiedSimplex2Idx_def]; exact Fintype.ofFinite _

/-- Generator matrix `[G_1, S_{q,k} \ G_2, ..., S_{q,k} \ G_s, S_{q,k}, ..., S_{q,k}]` of the
second modified simplex code. -/
noncomputable def modifiedSimplexGen2 (F : Type*) [Field F] (u : ℕ → ℕ) (s t k : ℕ) :
    Matrix (Fin k) (ModifiedSimplex2Idx F u s t k) F :=
  Matrix.of fun r idx ↦ match modifiedSimplex2IdxEquiv F u s t k idx with
    | Sum.inl p => p.1.rep r | Sum.inr (Sum.inl ⟨_, p⟩) => p.1.rep r
    | Sum.inr (Sum.inr ⟨_, p⟩) => p.rep r

/-- Defining equation for `modifiedSimplexGen2`. -/
theorem modifiedSimplexGen2_def (F : Type*) [Field F] (u : ℕ → ℕ) (s t k : ℕ) :
    modifiedSimplexGen2 F u s t k = Matrix.of fun r idx ↦
      match modifiedSimplex2IdxEquiv F u s t k idx with
      | Sum.inl p => p.1.rep r | Sum.inr (Sum.inl ⟨_, p⟩) => p.1.rep r
      | Sum.inr (Sum.inr ⟨_, p⟩) => p.rep r := rfl

/-- Entry evaluation of `modifiedSimplexGen2`. -/
@[simp, grind =]
theorem modifiedSimplexGen2_apply (F : Type*) [Field F] (u : ℕ → ℕ) (s t k : ℕ)
    (r : Fin k) (idx : ModifiedSimplex2Idx F u s t k) :
    modifiedSimplexGen2 F u s t k r idx = match modifiedSimplex2IdxEquiv F u s t k idx with
      | Sum.inl p => p.1.rep r | Sum.inr (Sum.inl ⟨_, p⟩) => p.1.rep r
      | Sum.inr (Sum.inr ⟨_, p⟩) => p.rep r := rfl

/-- The second modified simplex linear code generated by `modifiedSimplexGen2 F u s t k`. -/
noncomputable def modifiedSimplexCode2 (F : Type*) [Field F]
    (u : ℕ → ℕ) (s t k : ℕ) : LinearCode F (ModifiedSimplex2Idx F u s t k) :=
  (modifiedSimplexGen2 F u s t k).generatedBy

/-- Defining equation for `modifiedSimplexCode2`. -/
theorem modifiedSimplexCode2_def (F : Type*) [Field F]
    (u : ℕ → ℕ) (s t k : ℕ) :
    modifiedSimplexCode2 F u s t k = (modifiedSimplexGen2 F u s t k).generatedBy := rfl

/-- `modifiedSimplexGen2 F u s t k` is a generator matrix for `modifiedSimplexCode2 F u s t k`. -/
theorem isGeneratorMatrix_modifiedSimplexGen2 (F : Type*) [Field F]
    (u : ℕ → ℕ) (s t k : ℕ) :
    (modifiedSimplexCode2 F u s t k).IsGeneratorMatrix (modifiedSimplexGen2 F u s t k) := by
  rw [modifiedSimplexCode2_def]; exact Matrix.isGeneratorMatrix_generatedBy _

/-- Column-subspace counting formula for `modifiedSimplexGen2 F u s t k`. -/
theorem colMemSubspaceCount_modifiedSimplexGen2 (F : Type*) [Field F] [Fintype F]
    {u : ℕ → ℕ} {s t k : ℕ} (hs : 2 ≤ s) (hst : s ≤ t + 1) (W : Submodule F (Fin k → F)) :
    colMemSubspaceCount (modifiedSimplexGen2 F u s t k) W =
      t * ((Fintype.card F ^ Module.finrank F W - 1) / (Fintype.card F - 1)) +
        (Fintype.card F ^ Module.finrank F ↥(coordPrefixSubspace F k (u 1) ⊓ W) - 1) /
          (Fintype.card F - 1) -
        ∑ i ∈ Finset.Icc 2 s,
          (Fintype.card F ^ Module.finrank F ↥(coordPrefixSubspace F k (u i) ⊓ W) - 1) /
            (Fintype.card F - 1) := by
  classical
  set q := Fintype.card F
  let G₁ := (simplexGenMatrix F k).submatrix id (Subtype.val :
    {p : Projectivization F (Fin k → F) // p.rep ∈ coordPrefixSubspace F k (u 1)} → _)
  let G₂ : Matrix (Fin k) (Σ i : Fin (s - 1), {p : Projectivization F (Fin k → F) //
      p.rep ∉ coordPrefixSubspace F k (u (i.1 + 2))}) F := Matrix.of fun r idx ↦ idx.2.1.rep r
  let G_R : Matrix (Fin k) (Fin (t + 1 - s) × Projectivization F (Fin k → F)) F :=
    Matrix.of fun r idx ↦ idx.2.rep r
  have hrew : modifiedSimplexGen2 F u s t k = (Matrix.fromCols G₁
      (Matrix.fromCols G₂ G_R)).submatrix id (modifiedSimplex2IdxEquiv F u s t k) := by
    ext r idx; rcases h : modifiedSimplex2IdxEquiv F u s t k idx with a | ⟨i, p⟩ | ⟨j, c⟩ <;>
      simp [modifiedSimplexGen2_apply, Matrix.submatrix_apply, h, G₁, G₂, G_R]
  have hG₂ : colMemSubspaceCount G₂ W = ∑ i : Fin (s - 1),
      ((q ^ Module.finrank F W - 1) / (q - 1) -
        (q ^ Module.finrank F ↥(coordPrefixSubspace F k (u (i.1 + 2)) ⊓ W) - 1) / (q - 1)) := by
    rw [colMemSubspaceCount_def]
    have e₂ : {idx // G₂.col idx ∈ W} ≃ Σ i : Fin (s - 1),
        {p : {p : Projectivization F (Fin k → F) //
          p.rep ∉ coordPrefixSubspace F k (u (i.1 + 2))} //
          ((simplexGenMatrix F k).submatrix id Subtype.val).col p ∈ W} :=
      { toFun := fun idx ↦ ⟨idx.1.1, ⟨idx.1.2, by convert idx.2 using 1; ext; rfl⟩⟩
        invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, by convert p.2.2 using 1; ext; rfl⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Nat.card_congr e₂, Nat.card_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← colMemSubspaceCount_def]
      exact colMemSubspaceCount_simplex_filter_compl k (coordPrefixSubspace F k (u (i.1 + 2))) W
  have hGR : colMemSubspaceCount G_R W =
      (t + 1 - s) * ((q ^ Module.finrank F W - 1) / (q - 1)) := by
    rw [colMemSubspaceCount_def]
    have eR : {idx // G_R.col idx ∈ W} ≃ Fin (t + 1 - s) ×
        {p : Projectivization F (Fin k → F) // (simplexGenMatrix F k).col p ∈ W} :=
      { toFun := fun idx ↦ ⟨idx.1.1, ⟨idx.1.2, by convert idx.2 using 1; ext; rfl⟩⟩
        invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, by convert p.2.2 using 1; ext; rfl⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Nat.card_congr eR, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← colMemSubspaceCount_def, colMemSubspaceCount_simplexGenMatrix]
  rw [hrew, colMemSubspaceCount_submatrix_equiv, colMemSubspaceCount_fromCols,
    colMemSubspaceCount_fromCols, hG₂, hGR,
    ← sum_Icc_two_eq_sum_fin_sub (by omega : 1 ≤ s)
      (fun j ↦ (q ^ Module.finrank F W - 1) / (q - 1) -
        (q ^ Module.finrank F ↥(coordPrefixSubspace F k (u j) ⊓ W) - 1) / (q - 1)),
    sum_sub_eq_mul_sub _ _ _ fun _ _ ↦ pow_sub_one_div_mono Fintype.one_lt_card
      (Submodule.finrank_mono inf_le_right), Nat.card_Icc, show s + 1 - 2 = s - 1 by omega]
  dsimp only [G₁]; rw [colMemSubspaceCount_simplex_filter]
  have hle_s := sum_Icc_le_mul 2 (by omega : s + 1 - 2 ≤ s - 1)
    (fun i ↦ (q ^ Module.finrank F ↥(coordPrefixSubspace F k (u i) ⊓ W) - 1) / (q - 1))
    fun _ _ ↦ pow_sub_one_div_mono Fintype.one_lt_card (Submodule.finrank_mono inf_le_right)
  have hts : (s - 1) * ((q ^ Module.finrank F W - 1) / (q - 1)) +
      (t + 1 - s) * ((q ^ Module.finrank F W - 1) / (q - 1)) =
      t * ((q ^ Module.finrank F W - 1) / (q - 1)) := by
    rw [← add_mul, show s - 1 + (t + 1 - s) = t by omega]
  generalize (s - 1) * ((q ^ Module.finrank F W - 1) / (q - 1)) = S₁ at hle_s hts ⊢
  generalize (t + 1 - s) * ((q ^ Module.finrank F W - 1) / (q - 1)) = S₂ at hts ⊢
  generalize t * ((q ^ Module.finrank F W - 1) / (q - 1)) = T_all at hts ⊢
  generalize (∑ i ∈ Finset.Icc 2 s,
    (q ^ Module.finrank F ↥(coordPrefixSubspace F k (u i) ⊓ W) - 1) / (q - 1)) = U_sum
    at hle_s ⊢
  generalize (q ^ Module.finrank F ↥(coordPrefixSubspace F k (u 1) ⊓ W) - 1) / (q - 1) = L₁
  omega

/-- Block length of `modifiedSimplexCode2 F u s t k`. -/
theorem card_modifiedSimplex2Idx (F : Type*) [Field F] [Fintype F]
    {u : ℕ → ℕ} {s t k : ℕ} (hs : 2 ≤ s) (hst : s ≤ t + 1) (hu1 : u 1 = 1)
    (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) :
    Fintype.card (ModifiedSimplex2Idx F u s t k) =
      t * ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) -
        (∑ i ∈ Finset.Icc 2 s, (Fintype.card F ^ u i - 1) / (Fintype.card F - 1)) + 1 := by
  have htop := colMemSubspaceCount_modifiedSimplexGen2 F (u := u) hs hst
    (⊤ : Submodule F (Fin k → F))
  rw [colMemSubspaceCount_top, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    inf_top_eq, finrank_coordPrefixSubspace (huk ▸ le_of_lt_succ hu (by omega) le_rfl), hu1,
    pow_one, Nat.div_self (by have := Fintype.one_lt_card (α := F); omega),
    Finset.sum_congr rfl fun _ hi ↦ by
      rw [inf_top_eq, finrank_coordPrefixSubspace (u_le_k_mem hu huk hi)]] at htop
  have hle := sum_Icc_two_pow_sub_one_div_le (m := k) (Fintype.one_lt_card (α := F)) hst u
    (fun _ hi ↦ u_le_k_mem hu huk hi)
  generalize t * ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) = A at htop hle ⊢
  generalize (∑ i ∈ Finset.Icc 2 s, (Fintype.card F ^ u i - 1) / (Fintype.card F - 1)) = B
    at htop hle ⊢
  omega

/-- Full row rank of `modifiedSimplexGen2 F u s t k`. -/
theorem linearIndependent_row_modifiedSimplexGen2 (F : Type*) [Field F]
    {u : ℕ → ℕ} {s t k : ℕ} (hs : 2 ≤ s) (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) :
    LinearIndependent F (modifiedSimplexGen2 F u s t k).row := by
  have hlt_k : u 2 < k := huk ▸ lt_of_lt_succ hu (by omega : 2 < s + 1) le_rfl
  refine linearIndependent_row_of_simplexCompl (fun htop ↦ by
    have hdim := congrArg (fun M : Submodule F (Fin k → F) ↦ Module.finrank F M) htop
    rw [finrank_coordPrefixSubspace hlt_k.le, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at hdim; omega) fun p hp ↦
    ⟨(modifiedSimplex2IdxEquiv F u s t k).symm (Sum.inr (Sum.inl ⟨⟨0, by omega⟩, ⟨p, hp⟩⟩)), ?_⟩
  ext r; simp [Matrix.col_apply, modifiedSimplexGen2_apply]

/-- Dimension of `modifiedSimplexCode2 F u s t k` equals `k`. -/
@[simp]
theorem finrank_modifiedSimplexCode2 (F : Type*) [Field F]
    {u : ℕ → ℕ} {s t k : ℕ} (hs : 2 ≤ s) (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) :
    Module.finrank F (modifiedSimplexCode2 F u s t k) = k := by
  simpa using (LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (isGeneratorMatrix_modifiedSimplexGen2 F u s t k)
    (linearIndependent_row_modifiedSimplexGen2 F hs hu huk)).symm

end ModifiedSimplex2Base

/-! ### Generalized Hamming weights, minimum distance, and $r$-Griesmer optimality -/

section GHWAndRGriesmer

private lemma finrank_coordPrefix_inf_split {F : Type*} [Field F] {k r m : ℕ}
    (hrm : r + 1 ≤ m) (hmk : m ≤ k) :
    Module.finrank F ↥(coordPrefixSubspace F k m ⊓
      coordSpan F k (fun a ↦ a.1 = 0 ∨ r + 1 ≤ a.1)) = m - r := by
  have h0_not : (⟨0, by omega⟩ : Fin k) ∉
      Finset.univ.filter (fun a : Fin k ↦ r + 1 ≤ a.1 ∧ a.1 < m) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]; omega
  rw [coordPrefixSubspace_def, coordSpan_inf, finrank_coordSpan,
    show (Finset.univ.filter fun a : Fin k ↦ a.1 < m ∧ (a.1 = 0 ∨ r + 1 ≤ a.1)) =
      insert ⟨0, by omega⟩ (Finset.univ.filter fun a : Fin k ↦ r + 1 ≤ a.1 ∧ a.1 < m) by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega,
    Finset.card_insert_of_notMem h0_not, card_filter_Ico_fin hrm hmk]; omega

private lemma finrank_coordPrefix_inf_tail {F : Type*} [Field F] {k m r : ℕ} (hm : m ≤ k) :
    Module.finrank F ↥(coordPrefixSubspace F k m ⊓ coordSpan F k (fun a ↦ r ≤ a.1)) = m - r := by
  rw [coordPrefixSubspace_def, coordSpan_inf, finrank_coordSpan]
  rcases le_or_gt m r with hmr | hrm
  · rw [show (Finset.univ.filter fun a : Fin k ↦ a.1 < m ∧ r ≤ a.1) = ∅ by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]; omega, Finset.card_empty]; omega
  · rw [show (Finset.univ.filter fun a : Fin k ↦ a.1 < m ∧ r ≤ a.1) =
        Finset.univ.filter fun a : Fin k ↦ r ≤ a.1 ∧ a.1 < m by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm],
      card_filter_Ico_fin hrm.le hm]

private lemma finrank_coordPrefix_inf_ge_tail_sum {F : Type*} [Field F] [Fintype F]
    {u : ℕ → ℕ} {s k r : ℕ} (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k)
    {W : Submodule F (Fin k → F)} (hW : Module.finrank F W = k - r) (a : ℕ) :
    (∑ i ∈ Finset.Icc a s, (Fintype.card F ^ (u i - r) - 1) / (Fintype.card F - 1)) ≤
      ∑ i ∈ Finset.Icc a s,
        (Fintype.card F ^ Module.finrank F ↥(coordPrefixSubspace F k (u i) ⊓ W) - 1) /
          (Fintype.card F - 1) :=
  Finset.sum_le_sum fun _ hi ↦ pow_sub_one_div_mono Fintype.one_lt_card
    (finrank_inf_coordPrefixSubspace_ge (u_le_k_mem hu huk hi) hW)

/-- Generalized Hamming weights $d_r(C)$ ($1 \le r \le k$) of `modifiedSimplexCode2 F u s t k`. -/
theorem generalizedHammingWeight_modifiedSimplexCode2 (F : Type*) [Field F] [Fintype F]
    {u : ℕ → ℕ} {s t k r : ℕ} (hs : 2 ≤ s) (hst : s ≤ t + 1) (hu0 : u 0 = 0)
    (hu1 : u 1 = 1) (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k)
    (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    let q := Fintype.card F; let jr := modifiedSimplexJr u s r
    generalizedHammingWeight (modifiedSimplexCode2 F u s t k) r =
      if r < u 2 then t * ((q ^ k - q ^ (k - r)) / (q - 1)) -
          ∑ i ∈ Finset.Icc 2 s, (q ^ u i - q ^ (u i - r)) / (q - 1)
      else t * ((q ^ k - q ^ (k - r)) / (q - 1)) -
          (∑ i ∈ Finset.Icc 2 s, (q ^ u i - 1) / (q - 1)) +
          ∑ i ∈ Finset.Icc (jr + 1) s, (q ^ (u i - r) - 1) / (q - 1) + 1 := by
  intro q jr
  dsimp only [q, jr]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hu1_k : u 1 ≤ k := huk ▸ le_of_lt_succ hu (by omega) le_rfl
  have hu2_k : u 2 ≤ k := huk ▸ le_of_lt_succ hu (by omega) le_rfl
  obtain ⟨hjr_le, hjr_small, _⟩ := modifiedSimplexJr_spec hu0 hu r
  have hdim := finrank_modifiedSimplexCode2 F (t := t) hs hu huk
  have hcard := card_modifiedSimplex2Idx F hs hst hu1 hu huk
  have hmul_k := mul_pow_sub_one_div_split (k := k) (r := r) hq t
  have hu_sum_le := sum_Icc_le_mul 2 (by omega : s + 1 - 2 ≤ t)
    (fun i ↦ (Fintype.card F ^ u i - 1) / (Fintype.card F - 1)) fun _ hi ↦
    pow_sub_one_div_le_pow_sub_pow_div hq (u_lt_k_mem hu huk hi) hr1 hrk
  split_ifs with hr_lt
  · have hwit1 : Module.finrank F ↥(coordSpan F k fun a ↦ a.1 = 0 ∨ r + 1 ≤ a.1) = k - r := by
      rw [← top_inf_eq (coordSpan F k _), ← coordPrefixSubspace_self F k]
      exact finrank_coordPrefix_inf_split (by omega : r + 1 ≤ k) le_rfl
    have hle_u1 : coordPrefixSubspace F k (u 1) ≤
        coordSpan F k (fun a ↦ a.1 = 0 ∨ r + 1 ≤ a.1) := by
      rw [coordPrefixSubspace_def]; exact coordSpan_mono fun a ha ↦ Or.inl (by omega)
    rw [InformationTheory.generalizedHammingWeight_eq_of_colMemSubspaceCount_witness
      (isGeneratorMatrix_modifiedSimplexGen2 F u s t k)
      (linearIndependent_row_modifiedSimplexGen2 F hs hu huk) (by rw [hdim]; exact hrk)
      (fun W hW ↦ by
        rw [Fintype.card_fin] at hW; rw [colMemSubspaceCount_modifiedSimplexGen2 F hs hst W, hW]
        have hfin1 : Module.finrank F ↥(coordPrefixSubspace F k (u 1) ⊓ W) ≤ 1 := by
          simpa [hu1, finrank_coordPrefixSubspace hu1_k] using
            Submodule.finrank_mono (inf_le_left : coordPrefixSubspace F k (u 1) ⊓ W ≤ _)
        have hu1W : (Fintype.card F ^ Module.finrank F ↥(coordPrefixSubspace F k (u 1) ⊓ W) - 1) /
            (Fintype.card F - 1) ≤ 1 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hfin1 with h0 | h1
          · simp [h0]
          · rw [h1, pow_one, Nat.div_self (by omega)]
        exact tsub_le_tsub (Nat.add_le_add_left hu1W _)
          (finrank_coordPrefix_inf_ge_tail_sum hu huk hW 2))
      ⟨coordSpan F k (fun a ↦ a.1 = 0 ∨ r + 1 ≤ a.1), by rwa [Fintype.card_fin], by
        rw [colMemSubspaceCount_modifiedSimplexGen2 F hs hst _, hwit1,
          inf_eq_left.mpr hle_u1, finrank_coordPrefixSubspace hu1_k, hu1, pow_one,
          Nat.div_self (by omega : 0 < Fintype.card F - 1),
          Finset.sum_congr rfl fun i hi ↦ by
            have := u_ge_two_mem hu hi
            rw [finrank_coordPrefix_inf_split (by omega : r + 1 ≤ u i) (u_le_k_mem hu huk hi)]]⟩,
      hcard]
    have hsub_le := sum_Icc_two_pow_sub_one_div_le (m := k - r) hq hst (fun i ↦ u i - r)
      fun _ hi ↦ by have := u_le_k_mem (a := 2) hu huk hi; omega
    have hsplit_u := sum_Icc_pow_sub_one_div_add (a := 2) (s := s) (r := r) hq u
    generalize t * ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) = A at hmul_k ⊢
    generalize t * ((Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1)) = A₁
      at hmul_k hu_sum_le ⊢
    generalize t * ((Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1)) = A₂
      at hmul_k hsub_le ⊢
    generalize (∑ i ∈ Finset.Icc 2 s, (Fintype.card F ^ u i - 1) / (Fintype.card F - 1)) = U_sum
      at hu_sum_le hsplit_u ⊢
    generalize (∑ i ∈ Finset.Icc 2 s, (Fintype.card F ^ (u i - r) - 1) / (Fintype.card F - 1)) =
      U_sub at hsub_le hsplit_u ⊢
    generalize (∑ i ∈ Finset.Icc 2 s,
      (Fintype.card F ^ u i - Fintype.card F ^ (u i - r)) / (Fintype.card F - 1)) = U_diff
      at hsplit_u ⊢
    omega
  · have hr_ge : u 2 ≤ r := Nat.le_of_not_lt hr_lt
    have hjr2 : 2 ≤ modifiedSimplexJr u s r := by
      rw [modifiedSimplexJr_def]
      have h := Finset.le_sup (s := Finset.Icc 0 s) (f := fun i ↦ if u i ≤ r then i else 0)
        (b := 2) (Finset.mem_Icc.mpr ⟨Nat.zero_le 2, hs⟩)
      rwa [ite_eq_left hr_ge] at h
    have hm₂_le := sum_Icc_le_mul (s := s) (t := t) (modifiedSimplexJr u s r + 1) (by omega)
      (fun i ↦ (Fintype.card F ^ (u i - r) - 1) / (Fintype.card F - 1)) fun i hi ↦
      pow_sub_one_div_mono hq
        (show u i - r ≤ k - r by
          have := u_le_k_mem (a := modifiedSimplexJr u s r + 1) hu huk hi; omega)
    have hwit2 : Module.finrank F ↥(coordSpan F k fun a ↦ r ≤ a.1) = k - r := by
      rw [← top_inf_eq (coordSpan F k _), ← coordPrefixSubspace_self F k]
      exact finrank_coordPrefix_inf_tail le_rfl
    rw [InformationTheory.generalizedHammingWeight_eq_of_colMemSubspaceCount_witness
      (m := t * ((Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1)) -
        ∑ i ∈ Finset.Icc (modifiedSimplexJr u s r + 1) s,
          (Fintype.card F ^ (u i - r) - 1) / (Fintype.card F - 1))
      (isGeneratorMatrix_modifiedSimplexGen2 F u s t k)
      (linearIndependent_row_modifiedSimplexGen2 F hs hu huk) (by rw [hdim]; exact hrk)
      (fun W hW ↦ by
        rw [Fintype.card_fin] at hW; rw [colMemSubspaceCount_modifiedSimplexGen2 F hs hst W, hW,
          sum_Icc_split (by omega : 2 ≤ modifiedSimplexJr u s r + 1) hjr_le]
        have hu12 :
            (Fintype.card F ^ Module.finrank F ↥(coordPrefixSubspace F k (u 1) ⊓ W) - 1) /
              (Fintype.card F - 1) ≤
            ∑ i ∈ Finset.Icc 2 (modifiedSimplexJr u s r),
              (Fintype.card F ^ Module.finrank F ↥(coordPrefixSubspace F k (u i) ⊓ W) - 1) /
                (Fintype.card F - 1) :=
          (pow_sub_one_div_mono hq (Submodule.finrank_mono
            (inf_le_inf_right W (coordPrefixSubspace_mono F k
              (show u 1 ≤ u 2 from (hu 1 (by omega)).le))))).trans
            (Finset.single_le_sum
              (f := fun i ↦
                (Fintype.card F ^ Module.finrank F ↥(coordPrefixSubspace F k (u i) ⊓ W) - 1) /
                  (Fintype.card F - 1))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hjr2⟩))
        have htail_ge := finrank_coordPrefix_inf_ge_tail_sum hu huk hW
          (modifiedSimplexJr u s r + 1)
        generalize t * ((Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1)) = A₂
        generalize
          (Fintype.card F ^ Module.finrank F ↥(coordPrefixSubspace F k (u 1) ⊓ W) - 1) /
            (Fintype.card F - 1) = L₁ at hu12 ⊢
        generalize (∑ i ∈ Finset.Icc 2 (modifiedSimplexJr u s r),
          (Fintype.card F ^ Module.finrank F ↥(coordPrefixSubspace F k (u i) ⊓ W) - 1) /
            (Fintype.card F - 1)) = S_left at hu12 ⊢
        generalize (∑ i ∈ Finset.Icc (modifiedSimplexJr u s r + 1) s,
          (Fintype.card F ^ Module.finrank F ↥(coordPrefixSubspace F k (u i) ⊓ W) - 1) /
            (Fintype.card F - 1)) = S_right at htail_ge ⊢
        generalize (∑ i ∈ Finset.Icc (modifiedSimplexJr u s r + 1) s,
          (Fintype.card F ^ (u i - r) - 1) / (Fintype.card F - 1)) = D_right at htail_ge ⊢
        omega)
      ⟨coordSpan F k (fun a ↦ r ≤ a.1), by rwa [Fintype.card_fin], by
        rw [colMemSubspaceCount_modifiedSimplexGen2 F hs hst _, hwit2,
          finrank_coordPrefix_inf_tail hu1_k,
          show u 1 - r = 0 by have := hjr_small 1 (by omega); omega, pow_zero, Nat.sub_self,
          Nat.zero_div, add_zero,
          sum_Icc_split (by omega : 2 ≤ modifiedSimplexJr u s r + 1) hjr_le,
          Finset.sum_eq_zero fun i hi ↦ by
            rw [finrank_coordPrefix_inf_tail ((hjr_small i (Finset.mem_Icc.mp hi).2).trans hrk),
              show u i - r = 0 by have := hjr_small i (Finset.mem_Icc.mp hi).2; omega,
              pow_zero, Nat.sub_self, Nat.zero_div], zero_add,
          Finset.sum_congr rfl fun _ hi ↦ by
            rw [finrank_coordPrefix_inf_tail (u_le_k_mem hu huk hi)]]⟩,
      hcard]
    generalize t * ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) = A at hmul_k ⊢
    generalize t * ((Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1)) = A₁
      at hmul_k hu_sum_le ⊢
    generalize t * ((Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1)) = A₂
      at hmul_k hm₂_le ⊢
    generalize (∑ i ∈ Finset.Icc 2 s, (Fintype.card F ^ u i - 1) / (Fintype.card F - 1)) = U_sum
      at hu_sum_le ⊢
    generalize (∑ i ∈ Finset.Icc (modifiedSimplexJr u s r + 1) s,
      (Fintype.card F ^ (u i - r) - 1) / (Fintype.card F - 1)) = D_right at hm₂_le ⊢
    omega

/-- Minimum Hamming distance of `modifiedSimplexCode2 F u s t k`. -/
theorem hammingMinDist_modifiedSimplexCode2 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {u : ℕ → ℕ} {s t k : ℕ} (hs : 2 ≤ s) (hst : s ≤ t + 1) (hu0 : u 0 = 0)
    (hu1 : u 1 = 1) (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) :
    (modifiedSimplexCode2 F u s t k : Set (ModifiedSimplex2Idx F u s t k → F)).hammingMinDist =
      t * Fintype.card F ^ (k - 1) - ∑ i ∈ Finset.Icc 2 s, Fintype.card F ^ (u i - 1) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hk2 := two_le_of_lt_succ (by omega : 1 ≤ s) hu huk
  have hdim := finrank_modifiedSimplexCode2 F (t := t) hs hu huk
  have h12 : 1 < u 2 := by have h := hu 1 (by omega); change u 1 < u 2 at h; omega
  rw [← TauCeti.generalizedHammingWeight_one_eq_hammingMinDist (fun h ↦ by
      rw [h, finrank_bot] at hdim; omega),
    generalizedHammingWeight_modifiedSimplexCode2 F hs hst hu0 hu1 hu huk le_rfl (by omega),
    ite_eq_left h12, pow_sub_pow_div_pred hq (by omega),
    Finset.sum_congr rfl fun _ hi ↦ pow_sub_pow_div_pred hq (u_ge_one_mem (by omega) hu hi)]

private lemma qAdicTailSplit_u_sub {q s t k r δ : ℕ} (hq : 2 ≤ q) (hs : 2 ≤ s)
    (hst : s ≤ t + 1) {u : ℕ → ℕ} (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k)
    (hr1 : 1 ≤ r) (hr_le : r ≤ u 2) (hδ1 : δ ≤ 1) (hδ0 : δ = 1 → r = u 2) :
    let D₀ := t * q ^ (k - r) - ∑ i ∈ Finset.Icc 2 s, q ^ (u i - r)
    let d_r := D₀ * (∑ b ∈ Finset.range r, q ^ b) + δ
    rGriesmerBound q k r d_r =
      t * ((q ^ k - 1) / (q - 1)) - (∑ i ∈ Finset.Icc 2 s, (q ^ u i - 1) / (q - 1)) + δ := by
  intro D₀ d_r
  have hrk : r ≤ k := hr_le.trans (huk ▸ le_of_lt_succ hu (by omega : 2 ≤ s + 1) le_rfl)
  have hceil := InformationTheory.qAdicTailSplit_ceilDiv_sum hq (by omega : 1 ≤ t) hr1 hrk
    (Finset.Icc 2 s) (g := fun i ↦ u i - r)
    (fun a ha b hb hab ↦ by
      rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
      have := le_of_lt_succ hu ha.1 (ha.2.trans (Nat.le_succ s))
      have := lt_of_lt_succ hu hab (hb.2.trans (Nat.le_succ s)); change u a - r < u b - r; omega)
    (fun _ hi ↦ by have := u_ge_two_mem hu hi; have := u_lt_k_mem hu huk hi; omega)
    hδ1 (fun h1 ↦ ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hs⟩, by rw [hδ0 h1, Nat.sub_self]⟩)
  dsimp only at hceil; rw [rGriesmerBound_def]; dsimp only [d_r, D₀] at hceil ⊢
  rw [hceil, ← pow_sub_one_div_eq_sum hq k, Finset.sum_congr rfl fun i hi ↦ by
    rw [Nat.sub_add_cancel (hr_le.trans (u_ge_two_mem hu hi)), ← pow_sub_one_div_eq_sum hq (u i)]]

private lemma rGriesmerDefect_modifiedSimplexCode2_lt (F : Type*) [Field F] [Fintype F]
    {u : ℕ → ℕ} {s t k r : ℕ} (hs : 2 ≤ s) (hst : s ≤ t + 1) (hu0 : u 0 = 0)
    (hu1 : u 1 = 1) (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k)
    (hr1 : 1 ≤ r) (hr_lt : r < u 2) :
    rGriesmerDefect (modifiedSimplexCode2 F u s t k) r = 1 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hrk : r ≤ k :=
    ((hr_lt.trans_le (le_of_lt_succ hu (by omega : 2 ≤ s + 1) le_rfl)).trans_eq huk).le
  rw [rGriesmerDefect_def, finrank_modifiedSimplexCode2 F (t := t) hs hu huk,
    generalizedHammingWeight_modifiedSimplexCode2 F hs hst hu0 hu1 hu huk hr1 hrk,
    ite_eq_left hr_lt]
  set q := Fintype.card F; set P := ∑ b ∈ Finset.range r, q ^ b
  have hbound := qAdicTailSplit_u_sub hq hs hst hu huk hr1 hr_lt.le (Nat.zero_le 1)
    (fun h ↦ absurd h (by omega))
  dsimp only at hbound
  rw [show t * ((q ^ k - q ^ (k - r)) / (q - 1)) -
        ∑ i ∈ Finset.Icc 2 s, (q ^ u i - q ^ (u i - r)) / (q - 1) =
      (t * q ^ (k - r) - ∑ i ∈ Finset.Icc 2 s, q ^ (u i - r)) * P + 0 by
    rw [pow_sub_pow_sub_div_eq_mul_sum_range hq hrk, ← mul_assoc,
      Finset.sum_congr rfl fun _ hi ↦
        pow_sub_pow_sub_div_eq_mul_sum_range hq (hr_lt.le.trans (u_ge_two_mem hu hi)),
      ← Finset.sum_mul, Nat.mul_sub_right_distrib, add_zero],
    hbound, add_zero, card_modifiedSimplex2Idx F hs hst hu1 hu huk, Nat.add_sub_cancel_left]

/-- `modifiedSimplexCode2 F u s t k` is a `u 2`-Griesmer code, an almost Griesmer code, and a
distance-optimal code. -/
theorem isRGriesmerCode_modifiedSimplexCode2 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {u : ℕ → ℕ} {s t k : ℕ} (hs : 2 ≤ s) (hst : s ≤ t + 1) (hu0 : u 0 = 0)
    (hu1 : u 1 = 1) (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) :
    IsRGriesmerCode (modifiedSimplexCode2 F u s t k) (u 2) ∧
      IsAlmostGriesmerCode (modifiedSimplexCode2 F u s t k) ∧
      IsDistanceOptimalCode (modifiedSimplexCode2 F u s t k) := by
  classical
  set C := modifiedSimplexCode2 F u s t k; set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card; have ht : 1 ≤ t := by omega
  have hk2 := two_le_of_lt_succ (by omega : 1 ≤ s) hu huk
  have hdim : Module.finrank F C = k := finrank_modifiedSimplexCode2 F (t := t) hs hu huk
  have hcard := card_modifiedSimplex2Idx F hs hst hu1 hu huk
  have hu2_gt : 1 < u 2 := by have h := hu 1 (by omega); change u 1 < u 2 at h; omega
  have hu2_k : u 2 ≤ k := huk ▸ le_of_lt_succ hu (by omega) le_rfl
  have hAG : IsAlmostGriesmerCode C := by
    rw [InformationTheory.isAlmostGriesmerCode_iff_griesmerBound]
    have hg := InformationTheory.qAdicTailSplit_griesmerBound_eq hq ht (by omega : 1 ≤ k)
      (Finset.Icc 2 s) (g := fun i ↦ u i - 1)
      (fun a ha b hb hab ↦ by
        rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
        have := le_trans (by omega : 1 ≤ a) (id_le_of_lt_succ hu (ha.2.trans (Nat.le_succ s)))
        have := lt_of_lt_succ hu hab (hb.2.trans (Nat.le_succ s)); change u a - 1 < u b - 1; omega)
      (fun _ hi ↦ by have := u_ge_one_mem (by omega) hu hi; have := u_lt_k_mem hu huk hi; omega)
    dsimp only at hg; refine ⟨fun h ↦ by rw [h, finrank_bot] at hdim; omega, ?_⟩
    rw [hdim, hammingMinDist_modifiedSimplexCode2 F hs hst hu0 hu1 hu huk, hg, hcard,
      ← pow_sub_one_div_eq_sum hq k, Finset.sum_congr rfl fun i hi ↦ by
        have := u_ge_one_mem (by omega) hu hi
        rw [show u i - 1 + 1 = u i by omega, ← pow_sub_one_div_eq_sum hq (u i)]]
  have hrG : IsRGriesmerCode C (u 2) := by
    rw [InformationTheory.isRGriesmerCode_iff]
    refine ⟨by omega, by rw [hdim]; exact hu2_k, ?_, fun j hj1 hjlt ↦ ?_⟩
    · rw [InformationTheory.rGriesmerDefect_eq_zero_iff (by omega) (by rw [hdim]; exact hu2_k),
        hdim]
      have hjr2 : modifiedSimplexJr u s (u 2) = 2 := le_antisymm
        (Finset.sup_le fun i hi ↦ by
          split_ifs with hle
          · by_contra hgt
            have := lt_of_lt_succ hu (by omega : 2 < i)
              ((Finset.mem_Icc.mp hi).2.trans (Nat.le_succ s))
            omega
          · exact Nat.zero_le 2)
        (by rw [modifiedSimplexJr_def]
            have h := Finset.le_sup (s := Finset.Icc 0 s)
              (f := fun i ↦ if u i ≤ u 2 then i else 0) (b := 2)
              (Finset.mem_Icc.mpr ⟨Nat.zero_le 2, hs⟩)
            rwa [ite_eq_left le_rfl] at h)
      set P := ∑ b ∈ Finset.range (u 2), q ^ b; have h21 : (2 + 1 : ℕ) = 3 := rfl
      have hle_sum : (∑ i ∈ Finset.Icc 2 s, (q ^ u i - 1) / (q - 1)) ≤
          t * (q ^ (k - u 2) * P) :=
        sum_Icc_le_mul 2 (by omega : s + 1 - 2 ≤ t) _ fun _ hi ↦ by
          have h1 := pow_sub_one_div_le_pow_sub_pow_div hq (u_lt_k_mem hu huk hi)
            (by omega : 1 ≤ u 2) hu2_k
          rwa [pow_sub_pow_sub_div_eq_mul_sum_range hq hu2_k] at h1
      rw [sum_Icc_split (by omega : 2 ≤ 2 + 1) hs, Finset.Icc_self, Finset.sum_singleton,
        h21] at hle_sum
      have hadd3 : (∑ i ∈ Finset.Icc 3 s, (q ^ (u i - u 2) - 1) / (q - 1)) +
          ∑ i ∈ Finset.Icc 3 s, q ^ (u i - u 2) * P =
          ∑ i ∈ Finset.Icc 3 s, (q ^ u i - 1) / (q - 1) := by
        rw [← show (∑ i ∈ Finset.Icc 3 s, (q ^ u i - q ^ (u i - u 2)) / (q - 1)) =
            ∑ i ∈ Finset.Icc 3 s, q ^ (u i - u 2) * P from
          Finset.sum_congr rfl fun _ hi ↦ pow_sub_pow_sub_div_eq_mul_sum_range hq
            (u_ge_two_mem hu (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega,
              (Finset.mem_Icc.mp hi).2⟩))]
        exact sum_Icc_pow_sub_one_div_add hq u
      have hcomb : (q ^ u 2 - 1) / (q - 1) + ∑ i ∈ Finset.Icc 3 s, q ^ (u i - u 2) * P =
          (∑ i ∈ Finset.Icc 2 s, q ^ (u i - u 2)) * P := by
        rw [show (q ^ u 2 - 1) / (q - 1) = q ^ (u 2 - u 2) * P by
            simpa [Nat.sub_self, pow_zero] using
              pow_sub_pow_sub_div_eq_mul_sum_range hq (le_rfl : u 2 ≤ u 2),
          Finset.sum_mul, sum_Icc_split (by omega : 2 ≤ 2 + 1) hs,
          Finset.Icc_self, Finset.sum_singleton, h21]
      have hbound := qAdicTailSplit_u_sub hq hs hst hu huk (by omega) le_rfl le_rfl (fun _ ↦ rfl)
      dsimp only at hbound
      rw [generalizedHammingWeight_modifiedSimplexCode2 F hs hst hu0 hu1 hu huk (by omega) hu2_k,
        ite_eq_right (lt_irrefl _), hjr2, pow_sub_pow_sub_div_eq_mul_sum_range hq hu2_k,
        sum_Icc_split (by omega : 2 ≤ 2 + 1) hs, Finset.Icc_self, Finset.sum_singleton, h21,
        show t * (q ^ (k - u 2) * P) - ((q ^ u 2 - 1) / (q - 1) +
            ∑ i ∈ Finset.Icc 3 s, (q ^ u i - 1) / (q - 1)) +
          ∑ i ∈ Finset.Icc 3 s, (q ^ (u i - u 2) - 1) / (q - 1) + 1 =
          (t * q ^ (k - u 2) - ∑ i ∈ Finset.Icc 2 s, q ^ (u i - u 2)) * P + 1 by
          rw [Nat.mul_sub_right_distrib, mul_assoc t]
          generalize t * (q ^ (k - u 2) * P) = A_all at hle_sum ⊢
          generalize (q ^ u 2 - 1) / (q - 1) = U₂ at hle_sum hcomb ⊢
          generalize (∑ i ∈ Finset.Icc 3 s, (q ^ u i - 1) / (q - 1)) = U₃ at hle_sum hadd3 ⊢
          generalize (∑ i ∈ Finset.Icc 3 s, (q ^ (u i - u 2) - 1) / (q - 1)) = D₃ at hadd3 ⊢
          generalize (∑ i ∈ Finset.Icc 3 s, q ^ (u i - u 2) * P) = P₃ at hadd3 hcomb ⊢
          generalize (∑ i ∈ Finset.Icc 2 s, q ^ (u i - u 2)) * P = P_all at hcomb ⊢
          omega,
        hbound, hcard]
    · rw [rGriesmerDefect_modifiedSimplexCode2_lt F hs hst hu0 hu1 hu huk hj1 hjlt]
      exact one_ne_zero
  have hdvd : q ∣ (C : Set (ModifiedSimplex2Idx F u s t k → F)).hammingMinDist := by
    rw [hammingMinDist_modifiedSimplexCode2 F hs hst hu0 hu1 hu huk,
      ← show (k - 2) + 1 = k - 1 by omega, pow_succ', ← mul_assoc, mul_comm t q, mul_assoc,
      show (∑ i ∈ Finset.Icc 2 s, q ^ (u i - 1)) = q * ∑ i ∈ Finset.Icc 2 s, q ^ (u i - 2) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have := u_ge_two_mem hu hi; rw [show u i - 1 = (u i - 2) + 1 by omega, pow_succ']]
    exact ⟨t * q ^ (k - 2) - ∑ i ∈ Finset.Icc 2 s, q ^ (u i - 2),
      (Nat.mul_sub_left_distrib q _ _).symm⟩
  exact ⟨hrG, hAG, InformationTheory.isDistanceOptimalCode_of_isAlmostGriesmerCode_of_dvd
    hAG (by rw [hdim]; exact hk2) hdvd⟩

end GHWAndRGriesmer

end Papers.arxiv_2408_10005
