module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surender K. Jain, André Leroy, Ajit Iqbal
   Singh, "Products of Idempotents in Banach Algebras of Operators", arXiv:2411.10118
   (arXiv:2411.10118v1), https://arxiv.org/abs/2411.10118v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10118.DouglasFactorization
public import Papers.arxiv_2411_10118.LocalBlockTheory
public import Papers.arxiv_2411_10118.ShiftAndMatrixExamples

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Idempotent-Block and Invertible-Block Factorizations into Two Idempotents

This module formalizes Section 4.2 Part 2 (Theorem 4.10, Remark 4.11, Example 4.12, and
Theorem 4.13) of Surender K. Jain, André Leroy, and Ajit Iqbal Singh,
*Products of Idempotents in Banach Algebras of Operators* (`arXiv:2411.10118v1`), together with
finite-dimensional counterexamples for `README.md#formalization-notes` and infinite-dimensional
intended-domain
benchmarks on $\ell^2(\mathbb{N}, \mathbb{C}) \oplus_2 \ell^2(\mathbb{N}, \mathbb{C})$, under
standard Lean axioms.

## Main declarations

* Consistency condition C3 and idempotent-block factorizations (Remark 4.11 and Theorem 4.10):
  `consistencyC3`, `isIdempotentElem_localBlockResidual_zero_left_iff`,
  `eq_zero_or_two_le_topDim_of_isIdempotentElem_ne_id`,
  `two_le_topDim_of_isIdempotentElem_ne_zero_ne_id`, `consistencyC3_factorization`,
  `consistencyC3_iff_ker_le_of_mul_eq`, `ker_sub_comp_ne_bot_iff_of_isIdempotentElem`,
  `idempotentSubkerSet`, `uncountable_idempotentSubkerSet`, `idempotentSubker_factorizations`,
  `localBlockIdemp_eq_comp_iff_ker_le`, `uncountable_factorizations_of_idempotent_block`,
  `IsLocalBlockRep.uncountable_factorizations_of_idempotent_block`, and
  `exists_printed_zero_block22_counterexample`.
* Consistency condition C5, rank bounds, and invertible-block factorizations (Example 4.12 and
  Theorem 4.13): `consistencyC5`, `topDim_eq_of_continuousLinearEquiv`,
  `finrank_eq_and_even_and_rank_le_half_of_equiv`, `exists_invertible_blocks_rank_lt_half`,
  `isIdempotentElem_localBlockResidual_equiv_iff`, `gamma_delta_iff_consistency_equiv`,
  `invertible_blocks_factorization_equiv`, `uncountable_factorizations_of_invertible_blocks_equiv`,
  `invertible_blocks_factorization_bijective`, and
  `IsLocalBlockRep.uncountable_factorizations_of_invertible_blocks_bijective`.
* Infinite-dimensional intended-domain joint non-vacuity benchmarks on
  `WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ))`: `exists_l2Prod_idempotent_block_benchmark` and
  `exists_l2Prod_invertible_block_benchmark`.

## Source correspondence

* Section 4.2, Theorem 4.10 (`\label{tm:12}`, lines 1535–1588) and Remark 4.11 (lines 1592–1662):
  consistency condition C3 ($C = 0$, $D^2 = D$) and uncountable families of idempotent
  factorizations.
* Section 4.2, Example 4.12 (`\label{eg:16}`, lines 1749–1801) and Theorem 4.13
  (`\label{tm:16}`, lines 1803–1835): consistency condition C5 ($T_1 C^{-1} = T_2 D^{-1}$) for
  invertible $C$ and $D$, dimension/rank relations, and uncountable factorizations.

## Formalization Notes

* Theorem 4.10(ii) (`\label{tm:12}`, line 1570 in `arXiv:2411.10118v1`): the $(2,2)$ entry of
  $E_2$ is printed as $0$ instead of $D$ (cf. Remark 4.11(iv)–(v), lines 1627, 1649, 1657). With
  $(2,2)$ entry $0$, both $E_1 E_2 = T$ and $E_1' E_2 = T$ fail and distinctness of $E_2$ for
  distinct $D$ fails on $\mathbb{C}^3$ (`exists_printed_zero_block22_counterexample`).
* Example 4.12(i)(b) (`\label{eg:16}`, line 1759 in `arXiv:2411.10118v1`): on a space $X$ of
  dimension $n$, invertibility of $C \in \mathcal{B}(\mathcal{K}, \mathcal{L})$ forces $n$ even
  and $\mathrm{rank}(T) \le n / 2$ (with equality iff $\mathcal{R}(T) = \mathcal{K}$), rather than
  $\mathrm{rank}(T) = n / 2$ unconditionally; refuted on $\mathbb{C}^4$ with $\mathrm{rank}(T) = 1$
  (`exists_invertible_blocks_rank_lt_half`).
-/

public section

universe u

namespace Papers.arxiv_2411_10118

open Set Submodule ContinuousLinearMap
open scoped InnerProductSpace lp

private lemma ne_bot_of_mem_ne_zero {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {p : Submodule ℂ M} {x : M} (hx : x ∈ p) (hx0 : x ≠ 0) : p ≠ ⊥ :=
  fun h => hx0 ((Submodule.mem_bot ℂ).mp (h ▸ hx))

private noncomputable def coordCLM {n : ℕ} (i : Fin n) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).toContinuousLinearMap

@[simp] private lemma coordCLM_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℂ (Fin n)) :
    coordCLM i x = x i := rfl

/-! ### 1. Consistency Condition C3 and Idempotent Upper-Left Blocks (Remark 4.11 & Theorem 4.10) -/

section IdempotentBlocks

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Consistency condition `T₁ ∘L T₂ - T₂ = (T₁ ∘L B - T₂) ∘L D` governing idempotency of the
upper-triangular residual `localBlockResidual hKL T₁ T₂ B 0 D`. -/
def consistencyC3 {K L : Submodule ℂ X}
    (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (D : L →L[ℂ] L) : Prop :=
  T₁ ∘L T₂ - T₂ = (T₁ ∘L B - T₂) ∘L D

theorem consistencyC3_def {K L : Submodule ℂ X}
    (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (D : L →L[ℂ] L) :
    consistencyC3 T₁ T₂ B D = (T₁ ∘L T₂ - T₂ = (T₁ ∘L B - T₂) ∘L D) := by
  rfl

@[simp, grind =]
theorem consistencyC3_iff {K L : Submodule ℂ X}
    {T₁ : K →L[ℂ] K} {T₂ B : L →L[ℂ] K} {D : L →L[ℂ] L} :
    consistencyC3 T₁ T₂ B D ↔ T₁ ∘L T₂ - T₂ = (T₁ ∘L B - T₂) ∘L D := by
  rfl

/-- For `C = 0`, the residual operator `localBlockResidual hKL T₁ T₂ B 0 D` is idempotent if and
only if `T₁` is idempotent, `D` is idempotent, and `consistencyC3 T₁ T₂ B D` holds. -/
theorem isIdempotentElem_localBlockResidual_zero_left_iff {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (D : L →L[ℂ] L) :
    IsIdempotentElem (localBlockResidual hKL T₁ T₂ B 0 D) ↔
      IsIdempotentElem T₁ ∧ IsIdempotentElem D ∧ consistencyC3 T₁ T₂ B D := by
  rw [localBlockResidual_def, comp_zero, sub_zero, blockOp_isIdempotentElem_iff, consistencyC3_iff]
  simp only [comp_zero, zero_comp, add_zero, zero_add]
  constructor
  · rintro ⟨hT₁, h12, -, hD⟩
    have hD' : D ∘L D = D := hD
    refine ⟨hT₁, hD, ?_⟩
    have h12' : T₁ ∘L T₂ - T₁ ∘L B ∘L D + (T₂ ∘L D - B ∘L D) = T₂ - B ∘L D := by
      simpa [comp_sub, sub_comp, comp_assoc, hD'] using h12
    calc T₁ ∘L T₂ - T₂
        = (T₁ ∘L T₂ - T₁ ∘L B ∘L D + (T₂ ∘L D - B ∘L D)) - (T₂ - B ∘L D) +
            (T₁ ∘L B ∘L D - T₂ ∘L D) := by abel
      _ = (T₁ ∘L B - T₂) ∘L D := by rw [h12', sub_self, zero_add, sub_comp, comp_assoc]
  · rintro ⟨hT₁, hD, hC3⟩
    have hT₁' : T₁ ∘L T₁ = T₁ := hT₁
    have hD' : D ∘L D = D := hD
    refine ⟨hT₁', ?_, trivial, hD'⟩
    have hsub : (T₁ ∘L (T₂ - B ∘L D) + (T₂ - B ∘L D) ∘L D) - (T₂ - B ∘L D) =
        (T₁ ∘L T₂ - T₂) - (T₁ ∘L B - T₂) ∘L D := by
      simp only [comp_sub, sub_comp, comp_assoc, hD']
      abel
    exact sub_eq_zero.mp (hsub.trans (sub_eq_zero.mpr hC3))

/-- Every continuous idempotent operator `T₁ ≠ .id ℂ K` on a complex normed space `K` either is
zero or forces `2 ≤ topDim ℂ K`. -/
theorem eq_zero_or_two_le_topDim_of_isIdempotentElem_ne_id {G : Type u}
    [NormedAddCommGroup G] [NormedSpace ℂ G] {T₁ : G →L[ℂ] G}
    (hT₁ : IsIdempotentElem T₁) (hne : T₁ ≠ .id ℂ G) :
    T₁ = 0 ∨ 2 ≤ topDim ℂ G := by
  by_cases h0 : T₁ = 0
  · exact Or.inl h0
  · refine Or.inr (two_le_topDim_of_ne_bot_of_ne_top (range_ne_bot_of_ne_zero h0) fun htop => ?_)
    apply hne
    apply ContinuousLinearMap.ext
    intro x
    have hx : x ∈ LinearMap.range (T₁ : G →ₗ[ℂ] G) := htop ▸ Submodule.mem_top
    rcases hx with ⟨y, rfl⟩
    exact DFunLike.congr_fun hT₁.eq y

/-- Every nontrivial proper continuous idempotent operator `D` (`D ≠ 0` and `D ≠ .id ℂ L`) forces
`2 ≤ topDim ℂ L`. -/
theorem two_le_topDim_of_isIdempotentElem_ne_zero_ne_id {G : Type u}
    [NormedAddCommGroup G] [NormedSpace ℂ G] {D : G →L[ℂ] G}
    (hD : IsIdempotentElem D) (h0 : D ≠ 0) (hne : D ≠ .id ℂ G) :
    2 ≤ topDim ℂ G :=
  (eq_zero_or_two_le_topDim_of_isIdempotentElem_ne_id hD hne).resolve_left h0

/-- Under `IsIdempotentElem T₁`, `IsIdempotentElem D`, and `consistencyC3 T₁ T₂ B D`, the operators
`E₁ = localBlockIdemp hKL B` and `E₂ = blockOp hKL T₁ (T₂ - B ∘L D) 0 D` are idempotents whose
product equals `blockOp hKL T₁ T₂ 0 0`. -/
theorem consistencyC3_factorization {K L : Submodule ℂ X} (hKL : K.IsTopCompl L)
    {T₁ : K →L[ℂ] K} {T₂ B : L →L[ℂ] K} {D : L →L[ℂ] L}
    (hT₁ : IsIdempotentElem T₁) (hD : IsIdempotentElem D) (hC3 : consistencyC3 T₁ T₂ B D) :
    let E₁ := localBlockIdemp hKL B
    let E₂ := blockOp hKL T₁ (T₂ - B ∘L D) 0 D
    IsIdempotentElem E₁ ∧ IsIdempotentElem E₂ ∧
      E₁ * E₂ = blockOp hKL T₁ T₂ 0 0 ∧
      blockOp hKL T₁ T₂ 0 0 ∈ idempotentPow (X →L[ℂ] X) 2 := by
  intro E₁ E₂
  have hres_eq : E₂ = localBlockResidual hKL T₁ T₂ B 0 D := by
    simp [E₂, localBlockResidual_def]
  have hE₁ : IsIdempotentElem E₁ := isIdempotentElem_localBlockIdemp hKL B
  have hE₂ : IsIdempotentElem E₂ :=
    hres_eq ▸ (isIdempotentElem_localBlockResidual_zero_left_iff hKL T₁ T₂ B D).mpr ⟨hT₁, hD, hC3⟩
  have hmul : E₁ * E₂ = blockOp hKL T₁ T₂ 0 0 := by
    rw [hres_eq, localBlockIdemp_mul_localBlockResidual]
  exact ⟨hE₁, hE₂, hmul, mem_idempotentPow_two_iff.mpr ⟨E₁, E₂, hE₁, hE₂, hmul⟩⟩

/-- When `B ∘L D = T₂ ∘L D` (in particular for `B = T₂`, or for `B = T₂ ∘L D` when `D` is
idempotent) and `D` is idempotent, `consistencyC3 T₁ T₂ B D` is equivalent both to
`(.id ℂ K - T₁) ∘L T₂ ∘L (.id ℂ L - D) = 0` and to
`LinearMap.ker (D : L →ₗ[ℂ] L) ≤ LinearMap.ker (((.id ℂ K - T₁) ∘L T₂) : L →ₗ[ℂ] K)`. -/
theorem consistencyC3_iff_ker_le_of_mul_eq {K L : Submodule ℂ X}
    {T₁ : K →L[ℂ] K} {T₂ B : L →L[ℂ] K} {D : L →L[ℂ] L}
    (hD : IsIdempotentElem D) (hBD : B ∘L D = T₂ ∘L D) :
    (consistencyC3 T₁ T₂ B D ↔ (.id ℂ K - T₁) ∘L T₂ ∘L (.id ℂ L - D) = 0) ∧
      ((.id ℂ K - T₁) ∘L T₂ ∘L (.id ℂ L - D) = 0 ↔
        LinearMap.ker (D : L →ₗ[ℂ] L) ≤ LinearMap.ker (((.id ℂ K - T₁) ∘L T₂) : L →ₗ[ℂ] K)) := by
  have hRHS : (T₁ ∘L B - T₂) ∘L D = (T₁ ∘L T₂ - T₂) ∘L D := by
    rw [sub_comp, sub_comp, comp_assoc, hBD, comp_assoc]
  have hexpand : (.id ℂ K - T₁) ∘L T₂ ∘L (.id ℂ L - D) =
      (T₁ ∘L B - T₂) ∘L D - (T₁ ∘L T₂ - T₂) := by
    rw [hRHS]
    simp only [sub_comp, comp_sub, id_comp, comp_id, comp_assoc]
    abel
  refine ⟨?_, ?_⟩
  · rw [consistencyC3_iff, hexpand, sub_eq_zero, eq_comm]
  · constructor
    · intro h0 l hl
      have hDl : D l = 0 := hl
      have hsub : (.id ℂ L - D) l = l := by simp [sub_apply, hDl]
      have tapp := DFunLike.congr_fun h0 l
      rw [← comp_assoc, comp_apply, hsub, zero_apply] at tapp
      exact tapp
    · intro hle
      rw [← comp_assoc]
      apply ContinuousLinearMap.ext
      intro l
      have hl_ker : (.id ℂ L - D) l ∈ LinearMap.ker (D : L →ₗ[ℂ] L) := by
        change D (l - D l) = 0
        rw [map_sub, ← comp_apply, show D ∘L D = D from hD, sub_self]
      have h0 : ((.id ℂ K - T₁) ∘L T₂) ((.id ℂ L - D) l) = 0 := hle hl_ker
      rwa [← comp_apply] at h0

/-- Note that `LinearMap.ker (((.id ℂ K - T₁) ∘L T₂) : L →ₗ[ℂ] K)` coincides with
`LinearMap.ker ((T₂ - T₁ ∘L T₂) : L →ₗ[ℂ] K)`. -/
theorem ker_id_sub_comp_eq {K L : Submodule ℂ X} (T₁ : K →L[ℂ] K) (T₂ : L →L[ℂ] K) :
    LinearMap.ker (((.id ℂ K - T₁) ∘L T₂) : L →ₗ[ℂ] K) =
      LinearMap.ker ((T₂ - T₁ ∘L T₂) : L →ₗ[ℂ] K) := by
  ext l; simp

/-- When `T₁` is idempotent, `ker (T₂ - T₁ ∘L T₂) ≠ ⊥` holds if and only if either
`ker T₂ ≠ ⊥` or `range T₁ ⊓ range T₂ ≠ ⊥`. -/
theorem ker_sub_comp_ne_bot_iff_of_isIdempotentElem {K L : Submodule ℂ X}
    {T₁ : K →L[ℂ] K} (hT₁ : IsIdempotentElem T₁) (T₂ : L →L[ℂ] K) :
    LinearMap.ker ((T₂ - T₁ ∘L T₂) : L →ₗ[ℂ] K) ≠ ⊥ ↔
      LinearMap.ker (T₂ : L →ₗ[ℂ] K) ≠ ⊥ ∨
        LinearMap.range (T₁ : K →ₗ[ℂ] K) ⊓ LinearMap.range (T₂ : L →ₗ[ℂ] K) ≠ ⊥ := by
  constructor
  · intro hker
    obtain ⟨l, hl_ker, hl0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hfix : T₂ l - T₁ (T₂ l) = 0 := hl_ker
    by_cases hT₂l : T₂ l = 0
    · exact Or.inl (ne_bot_of_mem_ne_zero hT₂l hl0)
    · refine Or.inr (ne_bot_of_mem_ne_zero ⟨⟨T₂ l, (sub_eq_zero.mp hfix).symm⟩, ⟨l, rfl⟩⟩ hT₂l)
  · rintro (hker | hinf)
    · obtain ⟨l, hl_ker, hl0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      have hT₂l : T₂ l = 0 := hl_ker
      refine ne_bot_of_mem_ne_zero ?_ hl0
      change T₂ l - T₁ (T₂ l) = 0
      simp [hT₂l]
    · obtain ⟨y, ⟨⟨k, hk⟩, ⟨l, hl⟩⟩, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
      change T₁ k = y at hk; change T₂ l = y at hl
      have hl0 : l ≠ 0 := by rintro rfl; exact hy0 (by simpa using hl.symm)
      refine ne_bot_of_mem_ne_zero ?_ hl0
      change T₂ l - T₁ (T₂ l) = 0
      rw [hl, ← hk, ← comp_apply, show T₁ ∘L T₁ = T₁ from hT₁, sub_self]

/-- The admissible set of nontrivial proper continuous idempotents `D : L →L[ℂ] L` satisfying
`ker D ≤ ker (T₂ - T₁ ∘L T₂)`. -/
def idempotentSubkerSet {K L : Submodule ℂ X}
    (T₁ : K →L[ℂ] K) (T₂ : L →L[ℂ] K) : Set (L →L[ℂ] L) :=
  {D : L →L[ℂ] L |
    IsIdempotentElem D ∧
      LinearMap.ker (D : L →ₗ[ℂ] L) ≠ ⊥ ∧
      LinearMap.ker (D : L →ₗ[ℂ] L) ≠ ⊤ ∧
      LinearMap.ker (D : L →ₗ[ℂ] L) ≤ LinearMap.ker ((T₂ - T₁ ∘L T₂) : L →ₗ[ℂ] K)}

theorem idempotentSubkerSet_def {K L : Submodule ℂ X}
    (T₁ : K →L[ℂ] K) (T₂ : L →L[ℂ] K) :
    idempotentSubkerSet T₁ T₂ =
      {D : L →L[ℂ] L |
        IsIdempotentElem D ∧
          LinearMap.ker (D : L →ₗ[ℂ] L) ≠ ⊥ ∧
          LinearMap.ker (D : L →ₗ[ℂ] L) ≠ ⊤ ∧
          LinearMap.ker (D : L →ₗ[ℂ] L) ≤ LinearMap.ker ((T₂ - T₁ ∘L T₂) : L →ₗ[ℂ] K)} := by
  rfl

@[simp, grind =]
theorem mem_idempotentSubkerSet_iff {K L : Submodule ℂ X}
    {T₁ : K →L[ℂ] K} {T₂ : L →L[ℂ] K} {D : L →L[ℂ] L} :
    D ∈ idempotentSubkerSet T₁ T₂ ↔
      IsIdempotentElem D ∧
        LinearMap.ker (D : L →ₗ[ℂ] L) ≠ ⊥ ∧
        LinearMap.ker (D : L →ₗ[ℂ] L) ≠ ⊤ ∧
        LinearMap.ker (D : L →ₗ[ℂ] L) ≤ LinearMap.ker ((T₂ - T₁ ∘L T₂) : L →ₗ[ℂ] K) := by
  rfl

/-- Under `IsIdempotentElem T₁`, `ker T₂ ≠ ⊥ ∨ range T₁ ⊓ range T₂ ≠ ⊥`, and `2 ≤ topDim ℂ L`,
the set `idempotentSubkerSet T₁ T₂` is uncountable. -/
theorem uncountable_idempotentSubkerSet {K L : Submodule ℂ X}
    {T₁ : K →L[ℂ] K} {T₂ : L →L[ℂ] K}
    (hT₁ : IsIdempotentElem T₁)
    (hb : LinearMap.ker (T₂ : L →ₗ[ℂ] K) ≠ ⊥ ∨
      LinearMap.range (T₁ : K →ₗ[ℂ] K) ⊓ LinearMap.range (T₂ : L →ₗ[ℂ] K) ≠ ⊥)
    (hc : 2 ≤ topDim ℂ L) :
    Uncountable (idempotentSubkerSet T₁ T₂) := by
  have hker_ne : LinearMap.ker ((T₂ - T₁ ∘L T₂) : L →ₗ[ℂ] K) ≠ ⊥ :=
    (ker_sub_comp_ne_bot_iff_of_isIdempotentElem hT₁ T₂).mpr hb
  obtain ⟨l₀, hl₀_ker, hl₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let S₀ : Submodule ℂ L := Submodule.span ℂ ({l₀} : Set L)
  have hS₀_fd : FiniteDimensional ℂ S₀ :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton l₀)
  have hS₀_closed : IsClosed (S₀ : Set L) := S₀.isClosed_of_finiteDimensional
  have hS₀_ne_top : S₀ ≠ ⊤ := fun htop => by
    have hd : Dense ((S₀ : Submodule ℂ L) : Set L) := htop ▸ dense_univ
    have hle : topDim ℂ L ≤ 1 := by simpa [S₀] using topDim_le_of_dense_span hd
    exact not_le_of_gt (lt_of_le_of_lt hle (by norm_num : (1 : Cardinal.{u}) < 2)) hc
  have hnot_all : ¬ ∀ l : L, l ∈ S₀ := fun hall => hS₀_ne_top (eq_top_iff.mpr fun l _ => hall l)
  push Not at hnot_all
  rcases hnot_all with ⟨l₁, hl₁_not⟩
  have : IsClosed (S₀.toAddSubgroup : Set L) := hS₀_closed
  have hq_norm : ‖(Submodule.Quotient.mk l₁ : L ⧸ S₀)‖ ≠ 0 :=
    fun h0 => hl₁_not (QuotientAddGroup.norm_mk_eq_zero.mp h0)
  obtain ⟨g, -, hgl₁⟩ := exists_dual_vector ℂ (Submodule.Quotient.mk l₁ : L ⧸ S₀) hq_norm
  let ψ₀ : StrongDual ℂ L := g.comp ⟨S₀.mkQ, continuous_quot_mk⟩
  have hψ₀_l₀ : ψ₀ l₀ = 0 := by
    change g (S₀.mkQ l₀) = 0
    rw [Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero S₀).mpr (Submodule.mem_span_singleton_self l₀), map_zero]
  have hψ₀_l₁ : ψ₀ l₁ ≠ 0 := by
    change g (Submodule.Quotient.mk l₁) ≠ 0
    rw [hgl₁]; exact Complex.ofReal_ne_zero.mpr hq_norm
  let ψ : StrongDual ℂ L := (ψ₀ l₁)⁻¹ • ψ₀
  have hψ_l₀ : ψ l₀ = 0 := by simp [ψ, hψ₀_l₀]
  have hψ_l₁ : ψ l₁ = 1 := by simp [ψ, inv_mul_cancel₀ hψ₀_l₁]
  have hl₀_norm : ‖l₀‖ ≠ 0 := norm_ne_zero_iff.mpr hl₀_ne
  obtain ⟨φ₀, -, hφ₀_l₀⟩ := exists_dual_vector ℂ l₀ hl₀_norm
  have hφ₀_ne : φ₀ l₀ ≠ 0 := by rw [hφ₀_l₀]; exact Complex.ofReal_ne_zero.mpr hl₀_norm
  let φ : StrongDual ℂ L := (φ₀ l₀)⁻¹ • φ₀
  have hφ_l₀ : φ l₀ = 1 := by simp [φ, inv_mul_cancel₀ hφ₀_ne]
  let Dfam : ℝ → L →L[ℂ] L := fun t => .id ℂ L - (φ + (t : ℂ) • ψ).smulRight l₀
  have hDfam_mem : ∀ t : ℝ, Dfam t ∈ idempotentSubkerSet T₁ T₂ := fun t => by
    let f : StrongDual ℂ L := φ + (t : ℂ) • ψ
    have hf_l₀ : f l₀ = 1 := by simp [f, hφ_l₀, hψ_l₀]
    have hD_idem : IsIdempotentElem (Dfam t) := by
      apply ContinuousLinearMap.ext
      intro x
      change x - f x • l₀ - f (x - f x • l₀) • l₀ = x - f x • l₀
      rw [map_sub, map_smul, hf_l₀, smul_eq_mul, mul_one, sub_self, zero_smul, sub_zero]
    have hD_ker : LinearMap.ker (Dfam t : L →ₗ[ℂ] L) = S₀ := by
      ext x
      simp only [LinearMap.mem_ker, S₀, Submodule.mem_span_singleton]
      constructor
      · intro hx
        have hx' : x - f x • l₀ = 0 := hx
        exact ⟨f x, (sub_eq_zero.mp hx').symm⟩
      · rintro ⟨c, rfl⟩
        change c • l₀ - f (c • l₀) • l₀ = 0
        rw [map_smul, hf_l₀, smul_eq_mul, mul_one, sub_self]
    refine mem_idempotentSubkerSet_iff.mpr ⟨hD_idem, ?_, hD_ker ▸ hS₀_ne_top, ?_⟩
    · rw [hD_ker]
      exact ne_bot_of_mem_ne_zero (Submodule.mem_span_singleton_self l₀) hl₀_ne
    · rw [hD_ker, Submodule.span_singleton_le_iff_mem]
      exact hl₀_ker
  refine Function.Injective.uncountable (f := fun t : ℝ => (⟨Dfam t, hDfam_mem t⟩ :
    idempotentSubkerSet T₁ T₂)) fun t₁ t₂ ht => ?_
  have hD_eq : Dfam t₁ = Dfam t₂ := congrArg Subtype.val ht
  have hl₁_eq := DFunLike.congr_fun hD_eq l₁
  simp only [Dfam, sub_apply, id_apply, smulRight_apply, add_apply, smul_apply, hψ_l₁,
    smul_eq_mul, mul_one, sub_right_inj] at hl₁_eq
  have hscalar : φ l₁ + (t₁ : ℂ) = φ l₁ + (t₂ : ℂ) := smul_left_injective ℂ hl₀_ne hl₁_eq
  exact Complex.ofReal_injective (add_left_cancel hscalar)

/-- For every `D ∈ idempotentSubkerSet T₁ T₂`, both `(E₁, E₂)` and `(E₁', E₂)` with
`E₁ = localBlockIdemp hKL T₂`, `E₁' = localBlockIdemp hKL (T₂ ∘L D)`, and
`E₂ = blockOp hKL T₁ (T₂ ∘L (.id ℂ L - D)) 0 D` are idempotent factorizations of
`blockOp hKL T₁ T₂ 0 0`. -/
theorem idempotentSubker_factorizations {K L : Submodule ℂ X} (hKL : K.IsTopCompl L)
    {T₁ : K →L[ℂ] K} {T₂ : L →L[ℂ] K} {D : L →L[ℂ] L}
    (hT₁ : IsIdempotentElem T₁) (hD : D ∈ idempotentSubkerSet T₁ T₂) :
    let E₁ := localBlockIdemp hKL T₂
    let E₂ := blockOp hKL T₁ (T₂ ∘L (.id ℂ L - D)) 0 D
    let E₁' := localBlockIdemp hKL (T₂ ∘L D)
    IsIdempotentElem E₁ ∧ IsIdempotentElem E₂ ∧ IsIdempotentElem E₁' ∧
      blockOp hKL T₁ T₂ 0 0 = E₁ * E₂ ∧
      blockOp hKL T₁ T₂ 0 0 = E₁' * E₂ := by
  intro E₁ E₂ E₁'
  obtain ⟨hD_idem, -, -, hker_le⟩ := mem_idempotentSubkerSet_iff.mp hD
  rw [← ker_id_sub_comp_eq] at hker_le
  have hsub_eq : T₂ ∘L (.id ℂ L - D) = T₂ - T₂ ∘L D := by rw [comp_sub, comp_id]
  have hC3_1 : consistencyC3 T₁ T₂ T₂ D := by
    have ⟨h1, h2⟩ := consistencyC3_iff_ker_le_of_mul_eq (T₁ := T₁) (B := T₂) hD_idem rfl
    exact h1.mpr (h2.mpr hker_le)
  have hBD' : (T₂ ∘L D) ∘L D = T₂ ∘L D := by rw [comp_assoc, show D ∘L D = D from hD_idem]
  have hC3_2 : consistencyC3 T₁ T₂ (T₂ ∘L D) D := by
    have ⟨h1, h2⟩ := consistencyC3_iff_ker_le_of_mul_eq (T₁ := T₁) (B := T₂ ∘L D) hD_idem hBD'
    exact h1.mpr (h2.mpr hker_le)
  obtain ⟨hE₁, hE₂, hmul1, -⟩ := consistencyC3_factorization hKL hT₁ hD_idem hC3_1
  obtain ⟨hE₁', -, hmul2, -⟩ := consistencyC3_factorization hKL hT₁ hD_idem hC3_2
  have hE₂_eq : E₂ = blockOp hKL T₁ (T₂ - T₂ ∘L D) 0 D := by dsimp only [E₂]; rw [hsub_eq]
  have hE₂_eq' : E₂ = blockOp hKL T₁ (T₂ - (T₂ ∘L D) ∘L D) 0 D := by rw [hBD', hE₂_eq]
  refine ⟨hE₁, hE₂_eq ▸ hE₂, hE₁', ?_, ?_⟩
  · rw [hE₂_eq]; exact hmul1.symm
  · rw [hE₂_eq']; exact hmul2.symm

/-- For `D ∈ idempotentSubkerSet T₁ T₂`, `localBlockIdemp hKL T₂ = localBlockIdemp hKL (T₂ ∘L D)`
holds if and only if `ker D ≤ ker T₂`, which in turn forces `ker T₂ ≠ ⊥`. -/
theorem localBlockIdemp_eq_comp_iff_ker_le {K L : Submodule ℂ X} (hKL : K.IsTopCompl L)
    {T₁ : K →L[ℂ] K} {T₂ : L →L[ℂ] K} {D : L →L[ℂ] L}
    (hD : D ∈ idempotentSubkerSet T₁ T₂) :
    (localBlockIdemp hKL T₂ = localBlockIdemp hKL (T₂ ∘L D) ↔
      LinearMap.ker (D : L →ₗ[ℂ] L) ≤ LinearMap.ker (T₂ : L →ₗ[ℂ] K)) ∧
      (LinearMap.ker (D : L →ₗ[ℂ] L) ≤ LinearMap.ker (T₂ : L →ₗ[ℂ] K) →
        LinearMap.ker (T₂ : L →ₗ[ℂ] K) ≠ ⊥) := by
  obtain ⟨hD_idem, hD_bot, -, -⟩ := mem_idempotentSubkerSet_iff.mp hD
  refine ⟨?_, fun hle hT₂_bot => hD_bot (le_bot_iff.mp (hle.trans hT₂_bot.le))⟩
  rw [localBlockIdemp_def, localBlockIdemp_def, blockOp_eq_iff]
  simp only [true_and, and_true]
  constructor
  · intro hEq l hl
    have hDl : D l = 0 := hl
    have happ := DFunLike.congr_fun hEq l
    simpa [comp_apply, hDl] using happ
  · intro hle
    apply ContinuousLinearMap.ext
    intro l
    have hmem : l - D l ∈ LinearMap.ker (D : L →ₗ[ℂ] L) := by
      change D (l - D l) = 0
      rw [map_sub, ← comp_apply, show D ∘L D = D from hD_idem, sub_self]
    have hT₂0 : T₂ (l - D l) = 0 := hle hmem
    rw [map_sub, sub_eq_zero] at hT₂0
    exact hT₂0

/-- Distinct idempotents `D₁ ≠ D₂` yield distinct second factors
`blockOp hKL T₁ (T₂ ∘L (.id ℂ L - D)) 0 D`. -/
theorem blockOp_idempotentSubker_ne_of_ne {K L : Submodule ℂ X} (hKL : K.IsTopCompl L)
    (T₁ : K →L[ℂ] K) (T₂ : L →L[ℂ] K) {D₁ D₂ : L →L[ℂ] L} (hD : D₁ ≠ D₂) :
    blockOp hKL T₁ (T₂ ∘L (.id ℂ L - D₁)) 0 D₁ ≠
      blockOp hKL T₁ (T₂ ∘L (.id ℂ L - D₂)) 0 D₂ :=
  fun heq => hD (by simpa using congrArg (block22 hKL) heq)

/-- Complete idempotent-block factorization theorem on any complex normed space `X`: under
`IsIdempotentElem T₁`, `T₁ ≠ .id ℂ K` (forcing `T₁ = 0 ∨ 2 ≤ topDim ℂ K`),
`ker T₂ ≠ ⊥ ∨ range T₁ ⊓ range T₂ ≠ ⊥`, and `2 ≤ topDim ℂ L`, the operator
`T = blockOp hKL T₁ T₂ 0 0` admits uncountably many distinct idempotent factorizations
`P * Q = T`. -/
theorem uncountable_factorizations_of_idempotent_block {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) {T₁ : K →L[ℂ] K} {T₂ : L →L[ℂ] K}
    (ha : IsIdempotentElem T₁ ∧ T₁ ≠ .id ℂ K)
    (hb : LinearMap.ker (T₂ : L →ₗ[ℂ] K) ≠ ⊥ ∨
      LinearMap.range (T₁ : K →ₗ[ℂ] K) ⊓ LinearMap.range (T₂ : L →ₗ[ℂ] K) ≠ ⊥)
    (hc : 2 ≤ topDim ℂ L) :
    (T₁ = 0 ∨ 2 ≤ topDim ℂ K) ∧
      Uncountable (idempotentSubkerSet T₁ T₂) ∧
      Uncountable {PQ : (X →L[ℂ] X) × (X →L[ℂ] X) |
        IsIdempotentElem PQ.1 ∧ IsIdempotentElem PQ.2 ∧
          PQ.1 * PQ.2 = blockOp hKL T₁ T₂ 0 0} := by
  have hunc := uncountable_idempotentSubkerSet ha.1 hb hc
  refine ⟨eq_zero_or_two_le_topDim_of_isIdempotentElem_ne_id ha.1 ha.2, hunc, ?_⟩
  have : Uncountable (idempotentSubkerSet T₁ T₂) := hunc
  refine Function.Injective.uncountable
    (f := fun D : idempotentSubkerSet T₁ T₂ =>
      (⟨(localBlockIdemp hKL T₂, blockOp hKL T₁ (T₂ ∘L (.id ℂ L - D.1)) 0 D.1), ?_⟩ :
        {PQ : (X →L[ℂ] X) × (X →L[ℂ] X) |
          IsIdempotentElem PQ.1 ∧ IsIdempotentElem PQ.2 ∧
            PQ.1 * PQ.2 = blockOp hKL T₁ T₂ 0 0}))
    fun D₁ D₂ hEq => ?_
  · obtain ⟨hE₁, hE₂, -, hmul, -⟩ := idempotentSubker_factorizations hKL ha.1 D.2
    exact ⟨hE₁, hE₂, hmul.symm⟩
  · apply Subtype.ext
    by_contra hne
    exact blockOp_idempotentSubker_ne_of_ne hKL T₁ T₂ hne (Prod.mk.inj (congrArg Subtype.val hEq)).2

/-- Local-block-representation wrapper for idempotent-block factorizations. -/
theorem IsLocalBlockRep.uncountable_factorizations_of_idempotent_block
    {K L : Submodule ℂ X} {T : X →L[ℂ] X} (h : IsLocalBlockRep T K L)
    (ha : IsIdempotentElem (block11 h.isTopCompl T) ∧ block11 h.isTopCompl T ≠ .id ℂ K)
    (hb : LinearMap.ker (block12 h.isTopCompl T : L →ₗ[ℂ] K) ≠ ⊥ ∨
      LinearMap.range (block11 h.isTopCompl T : K →ₗ[ℂ] K) ⊓
        LinearMap.range (block12 h.isTopCompl T : L →ₗ[ℂ] K) ≠ ⊥)
    (hc : 2 ≤ topDim ℂ L) :
    Uncountable {PQ : (X →L[ℂ] X) × (X →L[ℂ] X) |
      IsIdempotentElem PQ.1 ∧ IsIdempotentElem PQ.2 ∧ PQ.1 * PQ.2 = T} := by
  have hunc := (Papers.arxiv_2411_10118.uncountable_factorizations_of_idempotent_block
    h.isTopCompl ha hb hc).2.2
  rwa [← h.eq_blockOp] at hunc

/-- Counterexample on $\mathbb{C}^3$ showing that if the `(2, 2)` block of `E₂` is replaced by `0`
instead of `D`, then for distinct admissible idempotents `D₁ ≠ D₂` in `idempotentSubkerSet T₁ T₂`,
both `E₁ * E₂_printed(D₁) ≠ T` and `E₁' * E₂_printed(D₁) ≠ T`, and
`E₂_printed(D₁) = E₂_printed(D₂)`. -/
theorem exists_printed_zero_block22_counterexample :
    2 ≤ topDim ℂ (EuclideanSpace ℂ (Fin 3)) ∧
      ∃ (K L : Submodule ℂ (EuclideanSpace ℂ (Fin 3))) (hKL : K.IsTopCompl L)
        (T₁ : K →L[ℂ] K) (T₂ : L →L[ℂ] K) (D₁ D₂ : L →L[ℂ] L),
        let T := blockOp hKL T₁ T₂ 0 0
        IsLocalBlockRep T K L ∧ T ≠ 1 ∧ ¬ IsIdempotentElem T ∧
          HasNonzeroRightAnnihilator T ∧
          IsIdempotentElem T₁ ∧ T₁ ≠ .id ℂ K ∧
          LinearMap.ker (T₂ : L →ₗ[ℂ] K) ≠ ⊥ ∧ 2 ≤ topDim ℂ L ∧
          D₁ ∈ idempotentSubkerSet T₁ T₂ ∧ D₂ ∈ idempotentSubkerSet T₁ T₂ ∧ D₁ ≠ D₂ ∧
          localBlockIdemp hKL T₂ * blockOp hKL T₁ (T₂ ∘L (.id ℂ L - D₁)) 0 0 ≠ T ∧
          localBlockIdemp hKL (T₂ ∘L D₁) * blockOp hKL T₁ (T₂ ∘L (.id ℂ L - D₁)) 0 0 ≠ T ∧
          blockOp hKL T₁ (T₂ ∘L (.id ℂ L - D₁)) 0 0 =
            blockOp hKL T₁ (T₂ ∘L (.id ℂ L - D₂)) 0 0 := by
  let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 (1 : ℂ)
  let e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 (1 : ℂ)
  have he₀_ne : e₀ ≠ 0 := fun h => by
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 0) h; simp [e₀] at h0
  have hdimH : 2 ≤ topDim ℂ (EuclideanSpace ℂ (Fin 3)) :=
    two_le_topDim_of_ne_zero_of_forall_ne_smul (e₂ := e₁) he₀_ne fun c hc => by
      have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 1) hc; simp [e₀, e₁] at h1
  let P : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    (coordCLM (0 : Fin 3)).smulRight e₀
  have hP : IsIdempotentElem P := by ext x j; fin_cases j <;> simp [P, e₀]
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) :=
    LinearMap.range (P : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))
  let L : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) :=
    LinearMap.ker (P : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))
  have hKL : K.IsTopCompl L := hP.isTopCompl
  have he₀K : e₀ ∈ K := ⟨e₀, by ext j; fin_cases j <;> simp [P, e₀]⟩
  have he₁L : e₁ ∈ L := by change P e₁ = 0; ext j; fin_cases j <;> simp [P, e₀, e₁]
  have he₂L : e₂ ∈ L := by change P e₂ = 0; ext j; fin_cases j <;> simp [P, e₀, e₂]
  let k₀ : K := ⟨e₀, he₀K⟩
  let l₁ : L := ⟨e₁, he₁L⟩
  let l₂ : L := ⟨e₂, he₂L⟩
  have hk₀_ne : k₀ ≠ 0 := fun h => he₀_ne (congrArg Subtype.val h)
  have hl₁_ne : l₁ ≠ 0 := fun h => by
    have h1 := congrArg (fun u : L => (u : EuclideanSpace ℂ (Fin 3)) 1) h; simp [l₁, e₁] at h1
  have hl₂_ne : l₂ ≠ 0 := fun h => by
    have h2 := congrArg (fun u : L => (u : EuclideanSpace ℂ (Fin 3)) 2) h; simp [l₂, e₂] at h2
  have hdimL : 2 ≤ topDim ℂ L :=
    two_le_topDim_of_ne_zero_of_forall_ne_smul (e₂ := l₂) hl₁_ne fun c hc => by
      have h2 := congrArg (fun u : L => (u : EuclideanSpace ℂ (Fin 3)) 2) hc
      simp [l₁, l₂, e₁, e₂] at h2
  have hProper : IsProperTopCompl K L := by
    refine isProperTopCompl_iff_left_proper.mpr
      ⟨ne_bot_of_mem_ne_zero he₀K he₀_ne, fun htop => ?_, hKL⟩
    have h0 : e₁ = 0 := (Submodule.mem_bot ℂ).mp (hKL.isCompl.inf_eq_bot ▸ ⟨htop ▸ trivial, he₁L⟩)
    exact hl₁_ne (Subtype.ext h0)
  let T₁ : K →L[ℂ] K := 0
  let φ₁ : L →L[ℂ] ℂ := (coordCLM (1 : Fin 3)).comp L.subtypeL
  let T₂ : L →L[ℂ] K := φ₁.smulRight k₀
  let T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) := blockOp hKL T₁ T₂ 0 0
  have hT_e₁ : T e₁ = e₀ := by
    simpa [T, T₂, φ₁, l₁, k₀, e₁] using blockOp_apply_right hKL T₁ T₂ 0 0 l₁
  have hT_e₀ : T e₀ = 0 := by
    simpa [T, T₁, k₀] using blockOp_apply_left hKL T₁ T₂ 0 0 k₀
  have hT_ne0 : T ≠ 0 := fun h0 => he₀_ne (by simpa [h0] using hT_e₁.symm)
  have hT_ne1 : T ≠ 1 := fun h1 => he₀_ne (by simpa [h1] using hT_e₀)
  have hT_not_idem : ¬ IsIdempotentElem T := fun hidem => he₀_ne <| by
    have h := DFunLike.congr_fun hidem.eq e₁
    change T (T e₁) = T e₁ at h
    rw [hT_e₁, hT_e₀] at h
    exact h.symm
  have hLeftAnn : HasNonzeroLeftAnnihilator T := by
    refine hasNonzeroLeftAnnihilator_iff.mpr ⟨(coordCLM (1 : Fin 3)).smulRight e₁, fun h0 => ?_, ?_⟩
    · have h := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 1) (DFunLike.congr_fun h0 e₁)
      simp [e₁] at h
    · have hrange : LinearMap.range
          (T : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) ≤ K :=
        (blockOp_range_le_left_iff hKL T₁ T₂ 0 0).mpr ⟨rfl, rfl⟩
      ext x j
      have hTxK : T x ∈ K := hrange ⟨x, rfl⟩
      rcases hTxK with ⟨y, hy⟩
      have hTx1 : (T x) 1 = 0 := by
        rw [← hy]; change (P y) 1 = 0; simp [P, e₀]
      change (((T x) 1) • e₁) j = 0
      simp [hTx1]
  have hLocal : IsLocalBlockRep T K L := by
    refine isLocalBlockRep_iff.mpr ⟨hT_ne0, hLeftAnn, hProper, ?_⟩
    exact Submodule.topologicalClosure_minimal _
      ((blockOp_range_le_left_iff hKL T₁ T₂ 0 0).mpr ⟨rfl, rfl⟩) hKL.isClosed
  have hkerT₂ : LinearMap.ker (T₂ : L →ₗ[ℂ] K) ≠ ⊥ :=
    ne_bot_of_mem_ne_zero (show T₂ l₂ = 0 by simp [T₂, φ₁, l₂, e₂]) hl₂_ne
  have hRightAnn : HasNonzeroRightAnnihilator T :=
    (hasNonzeroRightAnnihilator_blockOp_upper_iff hKL T₁ T₂).mpr (Or.inr (Or.inl hkerT₂))
  have hT₁_ne_id : T₁ ≠ .id ℂ K := fun hid => hk₀_ne <| by
    simpa [T₁] using (DFunLike.congr_fun hid k₀).symm
  let D₁ : L →L[ℂ] L := φ₁.smulRight l₁
  let D₂ : L →L[ℂ] L := φ₁.smulRight (l₁ + l₂)
  have hD_mem : ∀ v : L, (v : EuclideanSpace ℂ (Fin 3)) 1 = 1 →
      φ₁.smulRight v ∈ idempotentSubkerSet T₁ T₂ := by
    intro v hv1
    have hfv : φ₁ v = 1 := hv1
    have hidem : IsIdempotentElem (φ₁.smulRight v) := by
      apply ContinuousLinearMap.ext; intro u
      change φ₁ (φ₁ u • v) • v = φ₁ u • v
      rw [map_smul, hfv, smul_eq_mul, mul_one]
    have hv_ne : v ≠ 0 := fun h0 => by
      have h := congrArg (fun w : L => (w : EuclideanSpace ℂ (Fin 3)) 1) h0; simp [hv1] at h
    have hker : LinearMap.ker (φ₁.smulRight v : L →ₗ[ℂ] L) = LinearMap.ker (φ₁ : L →ₗ[ℂ] ℂ) := by
      ext u; simp [LinearMap.mem_ker, smul_eq_zero, hv_ne]
    refine mem_idempotentSubkerSet_iff.mpr ⟨hidem, ?_, ?_, ?_⟩
    · rw [hker]; exact ne_bot_of_mem_ne_zero (show φ₁ l₂ = 0 by simp [φ₁, l₂, e₂]) hl₂_ne
    · rw [hker]; intro htop
      have h0 : φ₁ l₁ = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
      simp [φ₁, l₁, e₁] at h0
    · rw [hker]; intro u hu
      have hu0 : φ₁ u = 0 := hu
      change (T₂ - T₁ ∘L T₂) u = 0
      simp [T₁, T₂, hu0]
  have hD₁_mem : D₁ ∈ idempotentSubkerSet T₁ T₂ := hD_mem l₁ (by simp [l₁, e₁])
  have hD₂_mem : D₂ ∈ idempotentSubkerSet T₁ T₂ := hD_mem (l₁ + l₂) (by simp [l₁, l₂, e₁, e₂])
  have hD_ne : D₁ ≠ D₂ := fun heq => by
    have h := congrArg (fun u : L => (u : EuclideanSpace ℂ (Fin 3)) 2) (DFunLike.congr_fun heq l₁)
    simp [D₁, D₂, φ₁, l₁, l₂, e₁, e₂] at h
  have hsub₁ : T₂ ∘L (.id ℂ L - D₁) = 0 := by
    apply ContinuousLinearMap.ext; intro u
    apply Subtype.ext
    ext j; fin_cases j <;> simp [T₂, D₁, φ₁, k₀, l₁, e₀, e₁]
  have hsub₂ : T₂ ∘L (.id ℂ L - D₂) = 0 := by
    apply ContinuousLinearMap.ext; intro u
    apply Subtype.ext
    ext j; fin_cases j <;> simp [T₂, D₂, φ₁, k₀, l₁, l₂, e₀, e₁, e₂]
  have hprint₁ : blockOp hKL T₁ (T₂ ∘L (.id ℂ L - D₁)) 0 0 = 0 := by simp [T₁, hsub₁]
  have hprint₂ : blockOp hKL T₁ (T₂ ∘L (.id ℂ L - D₂)) 0 0 = 0 := by simp [T₁, hsub₂]
  refine ⟨hdimH, K, L, hKL, T₁, T₂, D₁, D₂, hLocal, hT_ne1, hT_not_idem, hRightAnn,
    IsIdempotentElem.zero, hT₁_ne_id, hkerT₂, hdimL, hD₁_mem, hD₂_mem, hD_ne, ?_, ?_, ?_⟩
  · rw [hprint₁, mul_zero]; exact hT_ne0.symm
  · rw [hprint₁, mul_zero]; exact hT_ne0.symm
  · rw [hprint₁, hprint₂]

end IdempotentBlocks

/-! ### 2. Consistency Condition C5, Rank Bounds, and Invertible Blocks (Example 4.12) -/

section Example412

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Consistency condition `T₁ ∘L C' = T₂ ∘L D'` for continuous linear equivalences
`C' : L ≃L[ℂ] K` and `D' : L ≃L[ℂ] L`. -/
def consistencyC5 {K L : Submodule ℂ X}
    (T₁ : K →L[ℂ] K) (T₂ : L →L[ℂ] K) (C' : L ≃L[ℂ] K) (D' : L ≃L[ℂ] L) : Prop :=
  T₁ ∘L C'.toContinuousLinearMap = T₂ ∘L D'.toContinuousLinearMap

theorem consistencyC5_def {K L : Submodule ℂ X}
    (T₁ : K →L[ℂ] K) (T₂ : L →L[ℂ] K) (C' : L ≃L[ℂ] K) (D' : L ≃L[ℂ] L) :
    consistencyC5 T₁ T₂ C' D' =
      (T₁ ∘L C'.toContinuousLinearMap = T₂ ∘L D'.toContinuousLinearMap) := by
  rfl

@[simp, grind =]
theorem consistencyC5_iff {K L : Submodule ℂ X}
    {T₁ : K →L[ℂ] K} {T₂ : L →L[ℂ] K} {C' : L ≃L[ℂ] K} {D' : L ≃L[ℂ] L} :
    consistencyC5 T₁ T₂ C' D' ↔
      T₁ ∘L C'.toContinuousLinearMap = T₂ ∘L D'.toContinuousLinearMap := by
  rfl

/-- Existence of a continuous linear equivalence `C : K ≃L[ℂ] L` forces `topDim ℂ K = topDim ℂ L`.
-/
theorem topDim_eq_of_continuousLinearEquiv {K L : Submodule ℂ X} (C : K ≃L[ℂ] L) :
    topDim ℂ K = topDim ℂ L :=
  topDim_congr C

/-- On a finite-dimensional complex normed space `X = K ⊕ L` admitting `C : K ≃L[ℂ] L`,
`finrank ℂ K = finrank ℂ L`, `finrank ℂ X` is even, and for `T = blockOp hKL T₁ T₂ 0 0`,
`finrank ℂ (range T) ≤ finrank ℂ X / 2`, with equality if and only if `range T = K`. -/
theorem finrank_eq_and_even_and_rank_le_half_of_equiv [FiniteDimensional ℂ X]
    {K L : Submodule ℂ X} (hKL : K.IsTopCompl L) (C : K ≃L[ℂ] L)
    (T₁ : K →L[ℂ] K) (T₂ : L →L[ℂ] K) :
    let T := blockOp hKL T₁ T₂ 0 0
    Module.finrank ℂ K = Module.finrank ℂ L ∧
      Even (Module.finrank ℂ X) ∧
      Module.finrank ℂ (LinearMap.range (T : X →ₗ[ℂ] X)) ≤ Module.finrank ℂ X / 2 ∧
      (Module.finrank ℂ (LinearMap.range (T : X →ₗ[ℂ] X)) = Module.finrank ℂ X / 2 ↔
        LinearMap.range (T : X →ₗ[ℂ] X) = K) := by
  intro T
  have hKL_eq : Module.finrank ℂ K = Module.finrank ℂ L := C.toLinearEquiv.finrank_eq
  have hsum : Module.finrank ℂ K + Module.finrank ℂ L = Module.finrank ℂ X := by
    rw [← Module.finrank_prod, (K.prodEquivOfIsCompl L hKL.isCompl).finrank_eq]
  have hX_two : Module.finrank ℂ X = 2 * Module.finrank ℂ K := by omega
  have hdiv : Module.finrank ℂ X / 2 = Module.finrank ℂ K := by omega
  have hrange_le : LinearMap.range (T : X →ₗ[ℂ] X) ≤ K :=
    (blockOp_range_le_left_iff hKL T₁ T₂ 0 0).mpr ⟨rfl, rfl⟩
  refine ⟨hKL_eq, ⟨Module.finrank ℂ K, by omega⟩, ?_, ?_⟩
  · rw [hdiv]; exact Submodule.finrank_mono hrange_le
  · rw [hdiv]
    exact ⟨Submodule.eq_of_le_of_finrank_eq hrange_le, fun h => h ▸ rfl⟩

/-- For invertible blocks `C : K ≃L[ℂ] L` and `D : L ≃L[ℂ] L`, idempotency of
`localBlockResidual hKL T₁ T₂ B C D` (with `U = T₁ - B ∘L C` and `V = T₂ - B ∘L D`) is equivalent
both to the 4-equation system `(α) ∧ (β) ∧ (γ) ∧ (δ)` and to its reduced 2-equation core
`(γ) ∧ (δ)`. -/
theorem isIdempotentElem_localBlockResidual_equiv_iff {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K)
    (C : K ≃L[ℂ] L) (D : L ≃L[ℂ] L) :
    let c := C.toContinuousLinearMap
    let cInv := C.symm.toContinuousLinearMap
    let d := D.toContinuousLinearMap
    let dInv := D.symm.toContinuousLinearMap
    let U := T₁ - B ∘L c
    let V := T₂ - B ∘L d
    let eqAlpha := (V = U ∘L (.id ℂ K - U) ∘L cInv)
    let eqBeta := (V = (.id ℂ K - U) ∘L V ∘L dInv)
    let eqGamma := (U = .id ℂ K - cInv ∘L d ∘L c)
    let eqDelta := (V = cInv ∘L d ∘L (.id ℂ L - d))
    (IsIdempotentElem (localBlockResidual hKL T₁ T₂ B c d) ↔
      eqAlpha ∧ eqBeta ∧ eqGamma ∧ eqDelta) ∧
      ((eqAlpha ∧ eqBeta ∧ eqGamma ∧ eqDelta) ↔ eqGamma ∧ eqDelta) := by
  intro c cInv d dInv U V eqAlpha eqBeta eqGamma eqDelta
  have hc_right : c ∘L cInv = .id ℂ L := ContinuousLinearEquiv.coe_comp_coe_symm C
  have hc_left : cInv ∘L c = .id ℂ K := ContinuousLinearEquiv.coe_comp_coe_symm C.symm
  have hd_right : d ∘L dInv = .id ℂ L := ContinuousLinearEquiv.coe_comp_coe_symm D
  have hd_left : dInv ∘L d = .id ℂ L := ContinuousLinearEquiv.coe_comp_coe_symm D.symm
  have h1 : (U ∘L U + V ∘L c = U) ↔ eqAlpha := by
    dsimp only [eqAlpha]
    constructor
    · intro h
      have hVc : V ∘L c = U ∘L (.id ℂ K - U) := by
        rw [comp_sub, comp_id]; exact eq_sub_of_add_eq' h
      calc V = (V ∘L c) ∘L cInv := by rw [comp_assoc, hc_right, comp_id]
        _ = U ∘L (.id ℂ K - U) ∘L cInv := by rw [hVc, comp_assoc]
    · intro h
      have hVc : V ∘L c = U - U ∘L U := by
        rw [h, comp_assoc, comp_assoc, hc_left, comp_id, comp_sub, comp_id]
      rw [hVc]; abel
  have h2 : (U ∘L V + V ∘L d = V) ↔ eqBeta := by
    dsimp only [eqBeta]
    constructor
    · intro h
      have hVd : V ∘L d = (.id ℂ K - U) ∘L V := by
        rw [sub_comp (.id ℂ K) U V, id_comp]; exact eq_sub_of_add_eq' h
      calc V = (V ∘L d) ∘L dInv := by rw [comp_assoc, hd_right, comp_id]
        _ = (.id ℂ K - U) ∘L V ∘L dInv := by rw [hVd, comp_assoc]
    · intro h
      have hVd : V ∘L d = V - U ∘L V := by
        calc V ∘L d = ((.id ℂ K - U) ∘L V ∘L dInv) ∘L d := by rw [← h]
          _ = (.id ℂ K - U) ∘L V := by rw [comp_assoc, comp_assoc, hd_left, comp_id]
          _ = V - U ∘L V := by rw [sub_comp, id_comp]
      rw [hVd]; abel
  have h3 : (c ∘L U + d ∘L c = c) ↔ eqGamma := by
    dsimp only [eqGamma]
    constructor
    · intro h
      have hcU : c ∘L U = c - d ∘L c := eq_sub_of_add_eq h
      calc U = cInv ∘L (c ∘L U) := by rw [← comp_assoc, hc_left, id_comp]
        _ = .id ℂ K - cInv ∘L d ∘L c := by
          rw [hcU, comp_sub, hc_left, ← comp_assoc]
    · intro h
      rw [h, comp_sub, comp_id, ← comp_assoc, ← comp_assoc, hc_right, id_comp]; abel
  have h4 : (c ∘L V + d ∘L d = d) ↔ eqDelta := by
    dsimp only [eqDelta]
    constructor
    · intro h
      have hcV : c ∘L V = d ∘L (.id ℂ L - d) := by
        rw [comp_sub d (.id ℂ L) d, comp_id]; exact eq_sub_of_add_eq h
      calc V = cInv ∘L (c ∘L V) := by rw [← comp_assoc, hc_left, id_comp]
        _ = cInv ∘L (d ∘L (.id ℂ L - d)) := by rw [hcV]
        _ = cInv ∘L d ∘L (.id ℂ L - d) := by rw [← comp_assoc]
    · intro h
      rw [h, ← comp_assoc, ← comp_assoc, hc_right, id_comp, comp_sub, comp_id]; abel
  refine ⟨?_, ?_⟩
  · rw [localBlockResidual_def, blockOp_isIdempotentElem_iff]
    change (U ∘L U + V ∘L c = U ∧ U ∘L V + V ∘L d = V ∧
      c ∘L U + d ∘L c = c ∧ c ∘L V + d ∘L d = d) ↔ _
    rw [h1, h2, h3, h4]
  · refine ⟨fun ⟨_, _, hg, hd'⟩ => ⟨hg, hd'⟩, fun ⟨hg, hd'⟩ => ⟨?_, ?_, hg, hd'⟩⟩
    · dsimp only [eqAlpha]; rw [hg, hd']
      ext x
      have hc : ∀ y, c (cInv y) = y := DFunLike.congr_fun hc_right
      simp only [comp_apply, sub_apply, id_apply, map_sub, hc, sub_sub_cancel]
    · dsimp only [eqBeta]; rw [hg, hd']
      ext x
      have hc : ∀ y, c (cInv y) = y := DFunLike.congr_fun hc_right
      have hd : ∀ y, d (dInv y) = y := DFunLike.congr_fun hd_right
      simp only [comp_apply, sub_apply, id_apply, map_sub, hc, hd, sub_sub_cancel]

/-- Solving `(γ)` and `(δ)` for `B` yields `B = T₁ ∘L C⁻¹ - C⁻¹ ∘L (1 - D)` together with the
consistency condition `consistencyC5 T₁ T₂ C.symm D.symm` (`T₁ ∘L C⁻¹ = T₂ ∘L D⁻¹`). -/
theorem gamma_delta_iff_consistency_equiv {K L : Submodule ℂ X}
    (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (C : K ≃L[ℂ] L) (D : L ≃L[ℂ] L) :
    let c := C.toContinuousLinearMap
    let cInv := C.symm.toContinuousLinearMap
    let d := D.toContinuousLinearMap
    (T₁ - B ∘L c = .id ℂ K - cInv ∘L d ∘L c ∧
      T₂ - B ∘L d = cInv ∘L d ∘L (.id ℂ L - d)) ↔
      (B = T₁ ∘L cInv - cInv ∘L (.id ℂ L - d) ∧ consistencyC5 T₁ T₂ C.symm D.symm) := by
  intro c cInv d
  let dInv := D.symm.toContinuousLinearMap
  have hc_right : c ∘L cInv = .id ℂ L := ContinuousLinearEquiv.coe_comp_coe_symm C
  have hc_left : cInv ∘L c = .id ℂ K := ContinuousLinearEquiv.coe_comp_coe_symm C.symm
  have hd_right : d ∘L dInv = .id ℂ L := ContinuousLinearEquiv.coe_comp_coe_symm D
  have hd_left : dInv ∘L d = .id ℂ L := ContinuousLinearEquiv.coe_comp_coe_symm D.symm
  have hd_comm : d ∘L (.id ℂ L - d) = (.id ℂ L - d) ∘L d := by
    simp only [comp_sub, sub_comp, comp_id, id_comp]
  constructor
  · rintro ⟨hU, hV⟩
    have hBC : B ∘L c = T₁ - (.id ℂ K - cInv ∘L d ∘L c) :=
      eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hU).symm
    have hB1 : B = T₁ ∘L cInv - cInv ∘L (.id ℂ L - d) := by
      calc B = (B ∘L c) ∘L cInv := by rw [comp_assoc, hc_right, comp_id]
        _ = (T₁ - (.id ℂ K - cInv ∘L d ∘L c)) ∘L cInv := by rw [hBC]
        _ = T₁ ∘L cInv - cInv ∘L (.id ℂ L - d) := by
          simp only [sub_comp, id_comp, comp_sub, comp_id, comp_assoc, hc_right]
    have hBD : B ∘L d = T₂ - cInv ∘L ((.id ℂ L - d) ∘L d) := by
      rw [← hd_comm, ← comp_assoc]
      exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hV).symm
    have hB2 : B = T₂ ∘L dInv - cInv ∘L (.id ℂ L - d) := by
      calc B = (B ∘L d) ∘L dInv := by rw [comp_assoc, hd_right, comp_id]
        _ = (T₂ - cInv ∘L ((.id ℂ L - d) ∘L d)) ∘L dInv := by rw [hBD]
        _ = T₂ ∘L dInv - cInv ∘L (.id ℂ L - d) := by
          simp only [sub_comp, comp_assoc, hd_right, comp_id]
    refine ⟨hB1, ?_⟩
    rw [consistencyC5_iff]
    exact sub_left_inj.mp (hB1.symm.trans hB2)
  · rintro ⟨rfl, hC5⟩
    rw [consistencyC5_iff] at hC5
    have hB2 : T₁ ∘L cInv - cInv ∘L (.id ℂ L - d) = T₂ ∘L dInv - cInv ∘L (.id ℂ L - d) := by
      rw [hC5]
    refine ⟨?_, ?_⟩
    · simp only [sub_comp, comp_sub, comp_id, comp_assoc, hc_left]; abel
    · rw [hB2]
      simp only [sub_comp, comp_sub, comp_id, comp_assoc, hd_left]; abel

private noncomputable def finFourE (i : Fin 4) : EuclideanSpace ℂ (Fin 4) :=
  EuclideanSpace.single i (1 : ℂ)

private noncomputable def finFourProj :
    EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  (coordCLM (0 : Fin 4)).smulRight (finFourE 0) + (coordCLM (1 : Fin 4)).smulRight (finFourE 1)

private lemma isIdempotentElem_finFourProj : IsIdempotentElem finFourProj := by
  ext x j; fin_cases j <;> simp [finFourProj, finFourE]

private noncomputable def finFourK : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) :=
  LinearMap.range (finFourProj : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4))

private noncomputable def finFourL : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) :=
  LinearMap.ker (finFourProj : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4))

private lemma finFourK_isTopCompl : finFourK.IsTopCompl finFourL :=
  isIdempotentElem_finFourProj.isTopCompl

private lemma mem_finFourK_iff_coords (v : EuclideanSpace ℂ (Fin 4)) :
    v ∈ finFourK ↔ v 2 = 0 ∧ v 3 = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    change (finFourProj x) 2 = 0 ∧ (finFourProj x) 3 = 0
    simp [finFourProj, finFourE]
  · rintro ⟨h2, h3⟩
    refine ⟨v, ?_⟩
    change finFourProj v = v
    ext j; fin_cases j <;> simp [finFourProj, finFourE, h2, h3]

private lemma mem_finFourL_iff_coords (v : EuclideanSpace ℂ (Fin 4)) :
    v ∈ finFourL ↔ v 0 = 0 ∧ v 1 = 0 := by
  change finFourProj v = 0 ↔ v 0 = 0 ∧ v 1 = 0
  constructor
  · intro hv
    exact ⟨by
        simpa [finFourProj, finFourE] using congrArg (fun u : EuclideanSpace ℂ (Fin 4) => u 0) hv,
      by
        simpa [finFourProj, finFourE] using congrArg (fun u : EuclideanSpace ℂ (Fin 4) => u 1) hv⟩
  · rintro ⟨h0, h1⟩
    ext j; fin_cases j <;> simp [finFourProj, finFourE, h0, h1]

private noncomputable def finFourEquivC : finFourK ≃L[ℂ] finFourL := by
  have he₀K : finFourE 0 ∈ finFourK := (mem_finFourK_iff_coords _).mpr (by simp [finFourE])
  have he₁K : finFourE 1 ∈ finFourK := (mem_finFourK_iff_coords _).mpr (by simp [finFourE])
  have he₂L : finFourE 2 ∈ finFourL := (mem_finFourL_iff_coords _).mpr (by simp [finFourE])
  have he₃L : finFourE 3 ∈ finFourL := (mem_finFourL_iff_coords _).mpr (by simp [finFourE])
  let k₀ : finFourK := ⟨finFourE 0, he₀K⟩
  let k₁ : finFourK := ⟨finFourE 1, he₁K⟩
  let l₂ : finFourL := ⟨finFourE 2, he₂L⟩
  let l₃ : finFourL := ⟨finFourE 3, he₃L⟩
  let cTo : finFourK →L[ℂ] finFourL :=
    ((coordCLM (0 : Fin 4)).comp finFourK.subtypeL).smulRight l₂ +
      ((coordCLM (1 : Fin 4)).comp finFourK.subtypeL).smulRight l₃
  let cInv : finFourL →L[ℂ] finFourK :=
    ((coordCLM (2 : Fin 4)).comp finFourL.subtypeL).smulRight k₀ +
      ((coordCLM (3 : Fin 4)).comp finFourL.subtypeL).smulRight k₁
  exact ContinuousLinearEquiv.equivOfInverse cTo cInv
    (fun ⟨v, hv⟩ => by
      obtain ⟨hv2, hv3⟩ := (mem_finFourK_iff_coords v).mp hv
      apply Subtype.ext; ext j; fin_cases j <;>
        simp [cTo, cInv, k₀, k₁, l₂, l₃, finFourE, hv2, hv3])
    (fun ⟨y, hy⟩ => by
      obtain ⟨hy0, hy1⟩ := (mem_finFourL_iff_coords y).mp hy
      apply Subtype.ext; ext j; fin_cases j <;>
        simp [cTo, cInv, k₀, k₁, l₂, l₃, finFourE, hy0, hy1])

private noncomputable def finFourEquivD : finFourL ≃L[ℂ] finFourL :=
  ContinuousLinearEquiv.equivOfInverse ((2 : ℂ) • .id ℂ finFourL) ((2⁻¹ : ℂ) • .id ℂ finFourL)
    (fun u => by simp [smul_smul]) (fun u => by simp [smul_smul])

private noncomputable def finFourT₁ : finFourK →L[ℂ] finFourK :=
  ((coordCLM (0 : Fin 4)).comp finFourK.subtypeL).smulRight
    ((2 : ℂ) • ⟨finFourE 0, (mem_finFourK_iff_coords _).mpr (by simp [finFourE])⟩)

private noncomputable def finFourT₂ : finFourL →L[ℂ] finFourK :=
  finFourT₁ ∘L finFourEquivC.symm.toContinuousLinearMap ∘L finFourEquivD.toContinuousLinearMap

private noncomputable def finFourB : finFourL →L[ℂ] finFourK :=
  finFourT₁ ∘L finFourEquivC.symm.toContinuousLinearMap -
    finFourEquivC.symm.toContinuousLinearMap ∘L
      (.id ℂ finFourL - finFourEquivD.toContinuousLinearMap)

/-- Counterexample on $\mathbb{C}^4$ with invertible `C : K ≃L[ℂ] L` and `D : L ≃L[ℂ] L` (`D ≠ 1`),
`T₁ ≠ .id ℂ K`, `consistencyC5 T₁ T₂ C.symm D.symm`, and idempotent residual `localBlockResidual`,
yet `finrank ℂ (range T) = 1 < 4 / 2`. -/
theorem exists_invertible_blocks_rank_lt_half :
    Module.finrank ℂ (EuclideanSpace ℂ (Fin 4)) = 4 ∧
      ∃ (K L : Submodule ℂ (EuclideanSpace ℂ (Fin 4))) (hKL : K.IsTopCompl L)
        (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (C : K ≃L[ℂ] L) (D : L ≃L[ℂ] L),
        let T := blockOp hKL T₁ T₂ 0 0
        IsLocalBlockRep T K L ∧ T ≠ 1 ∧ ¬ IsIdempotentElem T ∧ HasNonzeroRightAnnihilator T ∧
          T₁ ≠ .id ℂ K ∧ C.toContinuousLinearMap ≠ 0 ∧ D.toContinuousLinearMap ≠ 0 ∧
          D ≠ ContinuousLinearEquiv.refl ℂ L ∧ consistencyC5 T₁ T₂ C.symm D.symm ∧
          IsIdempotentElem (localBlockResidual hKL T₁ T₂ B
            C.toContinuousLinearMap D.toContinuousLinearMap) ∧
          Module.finrank ℂ (LinearMap.range
            (T : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4))) = 1 := by
  have hfin4 : Module.finrank ℂ (EuclideanSpace ℂ (Fin 4)) = 4 := by simp
  have he₀_ne : finFourE 0 ≠ 0 := fun h => by
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) => v 0) h; simp [finFourE] at h0
  have he₀K : finFourE 0 ∈ finFourK := (mem_finFourK_iff_coords _).mpr (by simp [finFourE])
  have he₁K : finFourE 1 ∈ finFourK := (mem_finFourK_iff_coords _).mpr (by simp [finFourE])
  have he₂L : finFourE 2 ∈ finFourL := (mem_finFourL_iff_coords _).mpr (by simp [finFourE])
  let k₀ : finFourK := ⟨finFourE 0, he₀K⟩
  let k₁ : finFourK := ⟨finFourE 1, he₁K⟩
  let l₂ : finFourL := ⟨finFourE 2, he₂L⟩
  have hl₂_ne : l₂ ≠ 0 := fun h => by
    have h2 := congrArg (fun v : finFourL => (v : EuclideanSpace ℂ (Fin 4)) 2) h
    simp [l₂, finFourE] at h2
  have hProper : IsProperTopCompl finFourK finFourL := by
    refine isProperTopCompl_iff_left_proper.mpr
      ⟨ne_bot_of_mem_ne_zero he₀K he₀_ne, fun htop => ?_, finFourK_isTopCompl⟩
    have h0 : finFourE 2 = 0 :=
      (Submodule.mem_bot ℂ).mp (finFourK_isTopCompl.isCompl.inf_eq_bot ▸ ⟨htop ▸ trivial, he₂L⟩)
    exact hl₂_ne (Subtype.ext h0)
  let T : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
    blockOp finFourK_isTopCompl finFourT₁ finFourT₂ 0 0
  have hT_e₀ : T (finFourE 0) = (2 : ℂ) • finFourE 0 := by
    simpa [T, finFourT₁, k₀, finFourE] using
      blockOp_apply_left finFourK_isTopCompl finFourT₁ finFourT₂ 0 0 k₀
  have hT_ne0 : T ≠ 0 := fun h0 => he₀_ne <| by
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 4) => v 0) (h0 ▸ hT_e₀)
    simp [finFourE] at h
  have hT_ne1 : T ≠ 1 := fun h1 => by
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 4) => v 0) (h1 ▸ hT_e₀)
    norm_num [finFourE] at h
  have hT_not_idem : ¬ IsIdempotentElem T := fun hidem => by
    have h := DFunLike.congr_fun hidem.eq (finFourE 0)
    change T (T (finFourE 0)) = T (finFourE 0) at h; rw [hT_e₀, map_smul, hT_e₀] at h
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) => v 0) h; norm_num [finFourE] at h0
  have hLeftAnn : HasNonzeroLeftAnnihilator T := by
    refine hasNonzeroLeftAnnihilator_iff.mpr
      ⟨(coordCLM (2 : Fin 4)).smulRight (finFourE 2), fun h0 => ?_, ?_⟩
    · have h := congrArg (fun v : EuclideanSpace ℂ (Fin 4) => v 2)
        (DFunLike.congr_fun h0 (finFourE 2))
      simp [finFourE] at h
    · have hrange : LinearMap.range
          (T : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4)) ≤ finFourK :=
        (blockOp_range_le_left_iff finFourK_isTopCompl finFourT₁ finFourT₂ 0 0).mpr ⟨rfl, rfl⟩
      ext x j
      have hTx2 : (T x) 2 = 0 := ((mem_finFourK_iff_coords (T x)).mp (hrange ⟨x, rfl⟩)).1
      change ((T x) 2 • finFourE 2) j = 0; simp [hTx2]
  have hLocal : IsLocalBlockRep T finFourK finFourL := by
    refine isLocalBlockRep_iff.mpr ⟨hT_ne0, hLeftAnn, hProper, ?_⟩
    exact Submodule.topologicalClosure_minimal _
      ((blockOp_range_le_left_iff finFourK_isTopCompl finFourT₁ finFourT₂ 0 0).mpr ⟨rfl, rfl⟩)
      finFourK_isTopCompl.isClosed
  have hk₁_ne : k₁ ≠ 0 := fun h => by
    have h1 := congrArg (fun u : finFourK => (u : EuclideanSpace ℂ (Fin 4)) 1) h
    simp [k₁, finFourE] at h1
  have hkerT₁ : LinearMap.ker (finFourT₁ : finFourK →ₗ[ℂ] finFourK) ≠ ⊥ :=
    ne_bot_of_mem_ne_zero (show finFourT₁ k₁ = 0 by simp [finFourT₁, k₁, finFourE]) hk₁_ne
  have hRightAnn : HasNonzeroRightAnnihilator T :=
    (hasNonzeroRightAnnihilator_blockOp_upper_iff finFourK_isTopCompl finFourT₁ finFourT₂).mpr
      (Or.inl hkerT₁)
  have hT₁_ne_id : finFourT₁ ≠ .id ℂ finFourK := fun hid => hk₁_ne <| by
    have h := DFunLike.congr_fun hid k₁; simp [finFourT₁, k₁, finFourE] at h; exact h.symm
  have hC_ne0 : finFourEquivC.toContinuousLinearMap ≠ 0 := fun h0 => by
    have hk₀_ne : k₀ ≠ 0 := fun hk => he₀_ne (congrArg Subtype.val hk)
    exact hk₀_ne (finFourEquivC.injective
      ((DFunLike.congr_fun h0 k₀).trans (map_zero finFourEquivC).symm))
  have hD_ne0 : finFourEquivD.toContinuousLinearMap ≠ 0 := fun h0 =>
    hl₂_ne (finFourEquivD.injective
      ((DFunLike.congr_fun h0 l₂).trans (map_zero finFourEquivD).symm))
  have hD_ne_refl : finFourEquivD ≠ ContinuousLinearEquiv.refl ℂ finFourL := fun h1 => by
    have h := congrArg (fun f : finFourL ≃L[ℂ] finFourL =>
      (f l₂ : EuclideanSpace ℂ (Fin 4)) 2) h1
    norm_num [finFourEquivD, l₂, finFourE] at h
  have hC5 : consistencyC5 finFourT₁ finFourT₂ finFourEquivC.symm finFourEquivD.symm := by
    rw [consistencyC5_iff, finFourT₂]
    ext u
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe, finFourEquivD.apply_symm_apply]
  obtain ⟨hU, hV⟩ :=
    (gamma_delta_iff_consistency_equiv finFourT₁ finFourT₂ finFourB
      finFourEquivC finFourEquivD).mpr ⟨rfl, hC5⟩
  obtain ⟨hIdem_iff, hCore_iff⟩ :=
    isIdempotentElem_localBlockResidual_equiv_iff finFourK_isTopCompl finFourT₁ finFourT₂ finFourB
      finFourEquivC finFourEquivD
  have hres_idem : IsIdempotentElem
      (localBlockResidual finFourK_isTopCompl finFourT₁ finFourT₂ finFourB
        finFourEquivC.toContinuousLinearMap finFourEquivD.toContinuousLinearMap) :=
    hIdem_iff.mpr (hCore_iff.mpr ⟨hU, hV⟩)
  have hT₁_span : ∀ u : finFourK,
      (finFourT₁ u : EuclideanSpace ℂ (Fin 4)) ∈
        Submodule.span ℂ ({finFourE 0} : Set (EuclideanSpace ℂ (Fin 4))) := fun u =>
    Submodule.mem_span_singleton.mpr ⟨(u : EuclideanSpace ℂ (Fin 4)) 0 * 2, by
      change ((u : EuclideanSpace ℂ (Fin 4)) 0 * 2) • finFourE 0 =
        (u : EuclideanSpace ℂ (Fin 4)) 0 • (2 : ℂ) • finFourE 0
      rw [← smul_smul]⟩
  have hrange_eq : LinearMap.range
      (T : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4)) =
      Submodule.span ℂ ({finFourE 0} : Set (EuclideanSpace ℂ (Fin 4))) := by
    apply le_antisymm
    · rw [show T = blockOp finFourK_isTopCompl finFourT₁ finFourT₂ 0 0 from rfl,
        range_blockOp_upper, sup_le_iff]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩; exact hT₁_span u
      · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
        exact hT₁_span (finFourEquivC.symm (finFourEquivD v))
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨(2⁻¹ : ℂ) • finFourE 0, ?_⟩
      change T ((2⁻¹ : ℂ) • finFourE 0) = finFourE 0
      rw [map_smul, hT_e₀, smul_smul]; norm_num
  refine ⟨hfin4, finFourK, finFourL, finFourK_isTopCompl, finFourT₁, finFourT₂, finFourB,
    finFourEquivC, finFourEquivD, hLocal, hT_ne1, hT_not_idem, hRightAnn, hT₁_ne_id, hC_ne0,
    hD_ne0, hD_ne_refl, hC5, hres_idem, ?_⟩
  rw [hrange_eq, finrank_span_singleton he₀_ne]

end Example412

/-! ### 3. Invertible-Block Factorization Theorem (Theorem 4.13) -/

section Theorem413

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Under `consistencyC5 T₁ T₂ C.symm D.symm` (`T₁ ∘L C⁻¹ = T₂ ∘L D⁻¹`) for continuous linear
equivalences `C : K ≃L[ℂ] L` and `D : L ≃L[ℂ] L`, `topDim ℂ K = topDim ℂ L`,
`range T₁ = range T₂`, and `blockOp hKL T₁ T₂ 0 0` factors explicitly into two idempotents
`E₁ * E₂`. -/
theorem invertible_blocks_factorization_equiv {K L : Submodule ℂ X} (hKL : K.IsTopCompl L)
    {T₁ : K →L[ℂ] K} {T₂ : L →L[ℂ] K} (C : K ≃L[ℂ] L) (D : L ≃L[ℂ] L)
    (hC5 : consistencyC5 T₁ T₂ C.symm D.symm) :
    let c := C.toContinuousLinearMap
    let cInv := C.symm.toContinuousLinearMap
    let d := D.toContinuousLinearMap
    let E₁ := localBlockIdemp hKL (T₁ ∘L cInv - cInv ∘L (.id ℂ L - d))
    let E₂ := blockOp hKL (.id ℂ K - cInv ∘L d ∘L c) (cInv ∘L (.id ℂ L - d) ∘L d) c d
    topDim ℂ K = topDim ℂ L ∧
      LinearMap.range (T₁ : K →ₗ[ℂ] K) = LinearMap.range (T₂ : L →ₗ[ℂ] K) ∧
      IsIdempotentElem E₁ ∧ IsIdempotentElem E₂ ∧
      blockOp hKL T₁ T₂ 0 0 = E₁ * E₂ ∧
      blockOp hKL T₁ T₂ 0 0 ∈ idempotentPow (X →L[ℂ] X) 2 := by
  intro c cInv d E₁ E₂
  have hrange : LinearMap.range (T₁ : K →ₗ[ℂ] K) = LinearMap.range (T₂ : L →ₗ[ℂ] K) := by
    have hEq := consistencyC5_iff.mp hC5
    apply le_antisymm
    · rintro _ ⟨k, rfl⟩
      refine ⟨D.symm (C k), ?_⟩
      have h := DFunLike.congr_fun hEq (C k)
      simpa [comp_apply] using h.symm
    · rintro _ ⟨l, rfl⟩
      refine ⟨C.symm (D l), ?_⟩
      have h := DFunLike.congr_fun hEq (D l)
      simpa [comp_apply] using h
  let B : L →L[ℂ] K := T₁ ∘L cInv - cInv ∘L (.id ℂ L - d)
  obtain ⟨hU, hV⟩ := (gamma_delta_iff_consistency_equiv T₁ T₂ B C D).mpr ⟨rfl, hC5⟩
  obtain ⟨hIdem_iff, hCore_iff⟩ := isIdempotentElem_localBlockResidual_equiv_iff hKL T₁ T₂ B C D
  have hRes_idem : IsIdempotentElem (localBlockResidual hKL T₁ T₂ B c d) :=
    hIdem_iff.mpr (hCore_iff.mpr ⟨hU, hV⟩)
  have hE₂_eq : E₂ = localBlockResidual hKL T₁ T₂ B c d := by
    dsimp only [E₂, c, cInv, d]
    rw [localBlockResidual_def, hU, hV]
    congr 1
    simp only [comp_sub, sub_comp, comp_id, id_comp]
  have hE₁ : IsIdempotentElem E₁ := isIdempotentElem_localBlockIdemp hKL B
  have hE₂ : IsIdempotentElem E₂ := hE₂_eq ▸ hRes_idem
  have hmul : blockOp hKL T₁ T₂ 0 0 = E₁ * E₂ := by
    rw [hE₂_eq]; exact (localBlockIdemp_mul_localBlockResidual hKL T₁ T₂ B c d).symm
  exact ⟨topDim_congr C, hrange, hE₁, hE₂, hmul,
    mem_idempotentPow_two_iff.mpr ⟨E₁, E₂, hE₁, hE₂, hmul.symm⟩⟩

/-- When `2 ≤ topDim ℂ L`, the invertible-block relation `consistencyC5 T₁ T₂ C.symm D.symm` yields
uncountably many distinct idempotent factorizations of `blockOp hKL T₁ T₂ 0 0`. -/
theorem uncountable_factorizations_of_invertible_blocks_equiv {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) {T₁ : K →L[ℂ] K} {T₂ : L →L[ℂ] K}
    (C : K ≃L[ℂ] L) (D : L ≃L[ℂ] L) (hC5 : consistencyC5 T₁ T₂ C.symm D.symm)
    (hdimL : 2 ≤ topDim ℂ L) :
    Uncountable {PQ : (X →L[ℂ] X) × (X →L[ℂ] X) |
      IsIdempotentElem PQ.1 ∧ IsIdempotentElem PQ.2 ∧
        PQ.1 * PQ.2 = blockOp hKL T₁ T₂ 0 0} := by
  obtain ⟨l₀, hl₁, hli⟩ := two_le_topDim_iff_exists_linearIndependent.mp hdimL
  have hl₀_ne : l₀ ≠ 0 := hli.ne_zero (0 : Fin 2)
  have hDl₀_ne : D l₀ ≠ 0 := fun h0 => hl₀_ne (D.injective (h0.trans (map_zero D).symm))
  have hz_ne : ∀ t : ℝ, (1 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun t ht => by
    have hre := congrArg Complex.re ht; simp at hre
  let Dprime : ℝ → L ≃L[ℂ] L := fun t =>
    ContinuousLinearEquiv.equivOfInverse
      (((1 : ℂ) + (t : ℂ) * Complex.I) • .id ℂ L)
      ((((1 : ℂ) + (t : ℂ) * Complex.I))⁻¹ • .id ℂ L)
      (fun u => by simp [smul_smul, mul_inv_cancel₀ (hz_ne t)])
      (fun u => by simp [smul_smul, inv_mul_cancel₀ (hz_ne t)])
  let Cfam : ℝ → K ≃L[ℂ] L := fun t => C.trans (Dprime t)
  let Dfam : ℝ → L ≃L[ℂ] L := fun t => (Dprime t).trans D
  have hC5_fam : ∀ t : ℝ, consistencyC5 T₁ T₂ (Cfam t).symm (Dfam t).symm := fun t => by
    rw [consistencyC5_iff]
    have hEq := consistencyC5_iff.mp hC5
    apply ContinuousLinearMap.ext; intro u
    have h1 := DFunLike.congr_fun hEq ((Dprime t).symm u)
    have hcomm : D.symm ((Dprime t).symm u) = (Dprime t).symm (D.symm u) := by
      change D.symm ((((1 : ℂ) + (t : ℂ) * Complex.I))⁻¹ • u) =
        (((1 : ℂ) + (t : ℂ) * Complex.I))⁻¹ • D.symm u
      exact map_smul D.symm _ u
    simpa [Cfam, Dfam, comp_apply, hcomm] using h1
  let pairFam : ℝ → (X →L[ℂ] X) × (X →L[ℂ] X) := fun t =>
    let c := (Cfam t).toContinuousLinearMap
    let cInv := (Cfam t).symm.toContinuousLinearMap
    let d := (Dfam t).toContinuousLinearMap
    (localBlockIdemp hKL (T₁ ∘L cInv - cInv ∘L (.id ℂ L - d)),
      blockOp hKL (.id ℂ K - cInv ∘L d ∘L c) (cInv ∘L (.id ℂ L - d) ∘L d) c d)
  have hmem : ∀ t : ℝ, pairFam t ∈ {PQ : (X →L[ℂ] X) × (X →L[ℂ] X) |
      IsIdempotentElem PQ.1 ∧ IsIdempotentElem PQ.2 ∧
        PQ.1 * PQ.2 = blockOp hKL T₁ T₂ 0 0} := fun t => by
    obtain ⟨-, -, hE₁, hE₂, hmul, -⟩ :=
      invertible_blocks_factorization_equiv hKL (Cfam t) (Dfam t) (hC5_fam t)
    exact ⟨hE₁, hE₂, hmul.symm⟩
  refine Function.Injective.uncountable (f := fun t : ℝ => ⟨pairFam t, hmem t⟩) fun t₁ t₂ ht => ?_
  have hE₂_eq : (pairFam t₁).2 = (pairFam t₂).2 := (Prod.mk.inj (congrArg Subtype.val ht)).2
  have h22 : (Dfam t₁).toContinuousLinearMap = (Dfam t₂).toContinuousLinearMap := by
    simpa [pairFam] using congrArg (block22 hKL) hE₂_eq
  have hl₀_eq := DFunLike.congr_fun h22 l₀
  change D (((1 : ℂ) + (t₁ : ℂ) * Complex.I) • l₀) =
    D (((1 : ℂ) + (t₂ : ℂ) * Complex.I) • l₀) at hl₀_eq
  rw [map_smul, map_smul] at hl₀_eq
  have hsc := smul_left_injective ℂ hDl₀_ne hl₀_eq
  have him := congrArg Complex.im hsc
  simpa using him

/-- Banach-space bijective-operator formulation of invertible-block factorization: on a complete
complex normed space `X = K ⊕ L`, continuous bijections `C : K →L[ℂ] L` and `D : L →L[ℂ] L`
satisfying `T₁ C⁻¹ = T₂ D⁻¹` have continuous inverses by Banach's Open Mapping Theorem and yield an
idempotent factorization of `blockOp hKL T₁ T₂ 0 0` (and uncountably many when `2 ≤ topDim ℂ L`).
-/
theorem invertible_blocks_factorization_bijective [CompleteSpace X]
    {K L : Submodule ℂ X} (hKL : K.IsTopCompl L)
    {T₁ : K →L[ℂ] K} {T₂ : L →L[ℂ] K}
    {C : K →L[ℂ] L} {D : L →L[ℂ] L}
    (hC : Function.Bijective C) (hD : Function.Bijective D)
    (hC5 : (T₁ : K →ₗ[ℂ] K).comp (LinearEquiv.ofBijective (C : K →ₗ[ℂ] L) hC).symm.toLinearMap =
      (T₂ : L →ₗ[ℂ] K).comp (LinearEquiv.ofBijective (D : L →ₗ[ℂ] L) hD).symm.toLinearMap) :
    topDim ℂ K = topDim ℂ L ∧
      LinearMap.range (T₁ : K →ₗ[ℂ] K) = LinearMap.range (T₂ : L →ₗ[ℂ] K) ∧
      blockOp hKL T₁ T₂ 0 0 ∈ idempotentPow (X →L[ℂ] X) 2 ∧
      (2 ≤ topDim ℂ L →
        Uncountable {PQ : (X →L[ℂ] X) × (X →L[ℂ] X) |
          IsIdempotentElem PQ.1 ∧ IsIdempotentElem PQ.2 ∧
            PQ.1 * PQ.2 = blockOp hKL T₁ T₂ 0 0}) := by
  have : CompleteSpace K := hKL.isClosed.completeSpace_coe
  have : CompleteSpace L := hKL.isClosed'.completeSpace_coe
  let eC : K ≃L[ℂ] L := ContinuousLinearEquiv.ofBijective C
    (LinearMap.ker_eq_bot.mpr hC.1) (LinearMap.range_eq_top.mpr hC.2)
  let eD : L ≃L[ℂ] L := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hD.1) (LinearMap.range_eq_top.mpr hD.2)
  have hC5_equiv : consistencyC5 T₁ T₂ eC.symm eD.symm := by
    rw [consistencyC5_iff]
    apply ContinuousLinearMap.ext; intro l
    have hlin := LinearMap.congr_fun hC5 l
    have heC : (LinearEquiv.ofBijective (C : K →ₗ[ℂ] L) hC).symm l = eC.symm l := by
      apply hC.1
      calc C ((LinearEquiv.ofBijective (C : K →ₗ[ℂ] L) hC).symm l)
          = (LinearEquiv.ofBijective (C : K →ₗ[ℂ] L) hC)
              ((LinearEquiv.ofBijective (C : K →ₗ[ℂ] L) hC).symm l) := rfl
        _ = l := LinearEquiv.apply_symm_apply _ l
        _ = eC (eC.symm l) := (eC.apply_symm_apply l).symm
        _ = C (eC.symm l) := rfl
    have heD : (LinearEquiv.ofBijective (D : L →ₗ[ℂ] L) hD).symm l = eD.symm l := by
      apply hD.1
      calc D ((LinearEquiv.ofBijective (D : L →ₗ[ℂ] L) hD).symm l)
          = (LinearEquiv.ofBijective (D : L →ₗ[ℂ] L) hD)
              ((LinearEquiv.ofBijective (D : L →ₗ[ℂ] L) hD).symm l) := rfl
        _ = l := LinearEquiv.apply_symm_apply _ l
        _ = eD (eD.symm l) := (eD.apply_symm_apply l).symm
        _ = D (eD.symm l) := rfl
    simpa [LinearMap.comp_apply, comp_apply, heC, heD] using hlin
  obtain ⟨hdim, hrange, -, -, -, hmem⟩ := invertible_blocks_factorization_equiv hKL eC eD hC5_equiv
  exact ⟨hdim, hrange, hmem,
    uncountable_factorizations_of_invertible_blocks_equiv hKL eC eD hC5_equiv⟩

/-- Local-block-representation wrapper for Banach invertible-block factorizations. -/
theorem IsLocalBlockRep.uncountable_factorizations_of_invertible_blocks_bijective [CompleteSpace X]
    {K L : Submodule ℂ X} {T : X →L[ℂ] X} (h : IsLocalBlockRep T K L)
    {C : K →L[ℂ] L} {D : L →L[ℂ] L}
    (hC : Function.Bijective C) (hD : Function.Bijective D)
    (hC5 : (block11 h.isTopCompl T : K →ₗ[ℂ] K).comp
        (LinearEquiv.ofBijective (C : K →ₗ[ℂ] L) hC).symm.toLinearMap =
      (block12 h.isTopCompl T : L →ₗ[ℂ] K).comp
        (LinearEquiv.ofBijective (D : L →ₗ[ℂ] L) hD).symm.toLinearMap)
    (hdimL : 2 ≤ topDim ℂ L) :
    Uncountable {PQ : (X →L[ℂ] X) × (X →L[ℂ] X) |
      IsIdempotentElem PQ.1 ∧ IsIdempotentElem PQ.2 ∧ PQ.1 * PQ.2 = T} := by
  have hunc :=
    (invertible_blocks_factorization_bijective h.isTopCompl hC hD hC5).2.2.2 hdimL
  rwa [← h.eq_blockOp] at hunc

end Theorem413

/-! ### 4. Infinite-Dimensional Hilbert Benchmarks -/

section InfiniteDimBenchmarks

private noncomputable def l2ProdEv : WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ)) ≃L[ℂ] ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ) :=
  WithLp.prodContinuousLinearEquiv 2 ℂ ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ)
private noncomputable def l2ProdInl : ℓ²(ℕ, ℂ) →L[ℂ] WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ)) :=
  l2ProdEv.symm.toContinuousLinearMap ∘L ContinuousLinearMap.inl ℂ ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ)
private noncomputable def l2ProdInr : ℓ²(ℕ, ℂ) →L[ℂ] WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ)) :=
  l2ProdEv.symm.toContinuousLinearMap ∘L ContinuousLinearMap.inr ℂ ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ)
private noncomputable def l2ProdP₁ :
    WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ)) →L[ℂ] WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ)) :=
  l2ProdInl ∘L WithLp.fstL 2 ℂ ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ)
private lemma isIdempotentElem_l2ProdP₁ : IsIdempotentElem l2ProdP₁ :=
  ContinuousLinearMap.ext fun _ => l2ProdEv.injective (Prod.ext rfl rfl)
private noncomputable def l2ProdK : Submodule ℂ (WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ))) :=
  LinearMap.range l2ProdP₁.toLinearMap
private noncomputable def l2ProdL : Submodule ℂ (WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ))) :=
  LinearMap.ker l2ProdP₁.toLinearMap
private lemma l2ProdK_isTopCompl : l2ProdK.IsTopCompl l2ProdL :=
  isIdempotentElem_l2ProdP₁.isTopCompl
private lemma mem_l2ProdK_iff (z : WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ))) : z ∈ l2ProdK ↔ z.snd = 0 :=
  ⟨fun ⟨_, hw⟩ => hw ▸ rfl, fun hz => ⟨z, l2ProdEv.injective (Prod.ext rfl hz.symm)⟩⟩
private lemma mem_l2ProdL_iff (z : WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ))) : z ∈ l2ProdL ↔ z.fst = 0 :=
  ⟨fun hz => congrArg WithLp.fst (show l2ProdP₁ z = 0 from hz),
   fun hz => show l2ProdP₁ z = 0 from l2ProdEv.injective (Prod.ext hz rfl)⟩

private noncomputable def l2ProdEquivK : l2ProdK ≃L[ℂ] ℓ²(ℕ, ℂ) :=
  ContinuousLinearEquiv.equivOfInverse (WithLp.fstL 2 ℂ ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ) ∘L l2ProdK.subtypeL)
    (l2ProdInl.codRestrict l2ProdK fun _ => (mem_l2ProdK_iff _).mpr rfl)
    (fun k => Subtype.ext (l2ProdEv.injective (Prod.ext rfl ((mem_l2ProdK_iff k.1).mp k.2).symm)))
    (fun _ => rfl)
private noncomputable def l2ProdEquivL : l2ProdL ≃L[ℂ] ℓ²(ℕ, ℂ) :=
  ContinuousLinearEquiv.equivOfInverse (WithLp.sndL 2 ℂ ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ) ∘L l2ProdL.subtypeL)
    (l2ProdInr.codRestrict l2ProdL fun _ => (mem_l2ProdL_iff _).mpr rfl)
    (fun l => Subtype.ext (l2ProdEv.injective (Prod.ext ((mem_l2ProdL_iff l.1).mp l.2).symm rfl)))
    (fun _ => rfl)

private lemma topDim_of_equiv_l2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : E ≃L[ℂ] ℓ²(ℕ, ℂ)) : topDim ℂ E = Cardinal.aleph0 :=
  (topDim_congr e).trans <|
    (topDim_eq_card_hilbertBasis (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ))).trans Cardinal.mk_nat
private lemma topDim_l2ProdK : topDim ℂ l2ProdK = Cardinal.aleph0 := topDim_of_equiv_l2 l2ProdEquivK
private lemma topDim_l2ProdL : topDim ℂ l2ProdL = Cardinal.aleph0 := topDim_of_equiv_l2 l2ProdEquivL
private lemma two_le_topDim_l2ProdL : 2 ≤ topDim ℂ l2ProdL :=
  topDim_l2ProdL ▸ (Cardinal.ofNat_lt_aleph0 (n := 2)).le
private noncomputable def l2BasisK (i : ℕ) : l2ProdK := l2ProdEquivK.symm (lp.single 2 i (1 : ℂ))
private noncomputable def l2BasisL (i : ℕ) : l2ProdL := l2ProdEquivL.symm (lp.single 2 i (1 : ℂ))
private lemma l2Single_one_ne_zero (i : ℕ) : (lp.single 2 i (1 : ℂ) : ℓ²(ℕ, ℂ)) ≠ 0 :=
  fun h => by simpa [lp.single_apply] using congrArg (fun v : ℓ²(ℕ, ℂ) => v i) h
private lemma l2BasisK_ne_zero (i : ℕ) : l2BasisK i ≠ 0 :=
  fun h => l2Single_one_ne_zero i (l2ProdEquivK.symm.injective h)
private lemma l2BasisL_ne_zero (i : ℕ) : l2BasisL i ≠ 0 :=
  fun h => l2Single_one_ne_zero i (l2ProdEquivL.symm.injective h)

private lemma l2Prod_isLocalBlockRep {T₁ : l2ProdK →L[ℂ] l2ProdK} {T₂ : l2ProdL →L[ℂ] l2ProdK}
    (hT0 : blockOp l2ProdK_isTopCompl T₁ T₂ 0 0 ≠ 0) :
    IsLocalBlockRep (blockOp l2ProdK_isTopCompl T₁ T₂ 0 0) l2ProdK l2ProdL := by
  have hk₀ : (l2BasisK 0 : WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ))) ≠ 0 :=
    fun h => l2BasisK_ne_zero 0 (Subtype.ext h)
  have hl₀ : (l2BasisL 0 : WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ))) ≠ 0 :=
    fun h => l2BasisL_ne_zero 0 (Subtype.ext h)
  have hProper : IsProperTopCompl l2ProdK l2ProdL := isProperTopCompl_iff_left_proper.mpr
    ⟨ne_bot_of_mem_ne_zero (l2BasisK 0).2 hk₀, fun htop => hl₀ ((Submodule.mem_bot ℂ).mp
      (l2ProdK_isTopCompl.isCompl.inf_eq_bot ▸ ⟨htop ▸ trivial, (l2BasisL 0).2⟩)),
      l2ProdK_isTopCompl⟩
  have hrange : LinearMap.range (blockOp l2ProdK_isTopCompl T₁ T₂ 0 0).toLinearMap ≤ l2ProdK :=
    (blockOp_range_le_left_iff l2ProdK_isTopCompl T₁ T₂ 0 0).mpr ⟨rfl, rfl⟩
  have hLeftAnn : HasNonzeroLeftAnnihilator (blockOp l2ProdK_isTopCompl T₁ T₂ 0 0) := by
    refine hasNonzeroLeftAnnihilator_iff.mpr ⟨1 - l2ProdP₁, fun h0 => hl₀ ?_, ?_⟩
    · simpa [(sub_eq_zero.mp h0).symm] using (show l2ProdP₁ (l2BasisL 0) = 0 from (l2BasisL 0).2)
    · ext x; rcases hrange ⟨x, rfl⟩ with ⟨y, hy⟩
      have hy' : l2ProdP₁ y = blockOp l2ProdK_isTopCompl T₁ T₂ 0 0 x := hy
      change blockOp l2ProdK_isTopCompl T₁ T₂ 0 0 x -
        l2ProdP₁ (blockOp l2ProdK_isTopCompl T₁ T₂ 0 0 x) = 0
      rw [← hy', show l2ProdP₁ (l2ProdP₁ y) = l2ProdP₁ y from
        DFunLike.congr_fun isIdempotentElem_l2ProdP₁.eq y, sub_self]
  exact isLocalBlockRep_iff.mpr ⟨hT0, hLeftAnn, hProper,
    Submodule.topologicalClosure_minimal _ hrange l2ProdK_isTopCompl.isClosed⟩

private noncomputable def l2CoordProj (i : ℕ) : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 i).smulRight (lp.single 2 i (1 : ℂ))
@[simp] private lemma l2CoordProj_apply (i j : ℕ) (x : ℓ²(ℕ, ℂ)) :
    l2CoordProj i x j = x i * (lp.single 2 i (1 : ℂ) : ℓ²(ℕ, ℂ)) j := rfl
@[simp] private lemma l2CoordProj_single_self (i : ℕ) (c : ℂ) :
    l2CoordProj i (lp.single 2 i c) = lp.single 2 i c := by
  ext j; by_cases h : j = i <;> simp [h, lp.single_apply]
@[simp] private lemma l2CoordProj_single_of_ne {i k : ℕ} (hik : i ≠ k) (c : ℂ) :
    l2CoordProj i (lp.single 2 k c) = 0 := by ext j; simp [lp.single_apply, hik.symm]
private lemma isIdempotentElem_l2CoordProj (i : ℕ) : IsIdempotentElem (l2CoordProj i) := by
  ext x j; by_cases h : j = i <;> simp [h, lp.single_apply]
private noncomputable def l2Lift11 (A : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) : l2ProdK →L[ℂ] l2ProdK :=
  l2ProdEquivK.symm.toContinuousLinearMap ∘L A ∘L l2ProdEquivK.toContinuousLinearMap
private noncomputable def l2Lift12 (A : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) : l2ProdL →L[ℂ] l2ProdK :=
  l2ProdEquivK.symm.toContinuousLinearMap ∘L A ∘L l2ProdEquivL.toContinuousLinearMap
@[simp] private lemma l2Lift11_symm_apply (A : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) (x : ℓ²(ℕ, ℂ)) :
    l2Lift11 A (l2ProdEquivK.symm x) = l2ProdEquivK.symm (A x) := by simp [l2Lift11]
@[simp] private lemma l2Lift12_symm_apply (A : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) (y : ℓ²(ℕ, ℂ)) :
    l2Lift12 A (l2ProdEquivL.symm y) = l2ProdEquivK.symm (A y) := by simp [l2Lift12]
private lemma ofBijective_symm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃L[ℂ] F) (y : F) :
    (LinearEquiv.ofBijective (e.toContinuousLinearMap : E →ₗ[ℂ] F) e.bijective).symm y =
      e.symm y := by
  let f := LinearEquiv.ofBijective (e.toContinuousLinearMap : E →ₗ[ℂ] F) e.bijective
  exact e.injective ((show e (f.symm y) = y from f.apply_symm_apply y).trans
    (e.apply_symm_apply y).symm)

/-- Infinite-dimensional Hilbert benchmark on
`WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)` jointly inhabiting all hypotheses and
conclusions of the idempotent-block factorization theorem with a non-idempotent operator `T` whose
upper-left block is a nonzero proper idempotent and whose upper-right block has both nontrivial
kernel and nontrivial range intersection with the upper-left block. -/
theorem exists_l2Prod_idempotent_block_benchmark :
    ∃ (K L : Submodule ℂ (WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)))
      (T : _ →L[ℂ] _) (h : IsLocalBlockRep T K L),
      topDim ℂ K = Cardinal.aleph0 ∧ topDim ℂ L = Cardinal.aleph0 ∧ 2 ≤ topDim ℂ L ∧
      ¬ IsIdempotentElem T ∧ HasNonzeroRightAnnihilator T ∧
      IsIdempotentElem (block11 h.isTopCompl T) ∧
      block11 h.isTopCompl T ≠ 0 ∧ block11 h.isTopCompl T ≠ .id ℂ K ∧
      LinearMap.ker (block12 h.isTopCompl T : L →ₗ[ℂ] K) ≠ ⊥ ∧
      LinearMap.range (block11 h.isTopCompl T : K →ₗ[ℂ] K) ⊓
        LinearMap.range (block12 h.isTopCompl T : L →ₗ[ℂ] K) ≠ ⊥ ∧
      T ∈ idempotentPow _ 2 ∧ Uncountable {PQ : (_ →L[ℂ] _) × (_ →L[ℂ] _) |
        IsIdempotentElem PQ.1 ∧ IsIdempotentElem PQ.2 ∧ PQ.1 * PQ.2 = T} := by
  let T₁ : l2ProdK →L[ℂ] l2ProdK := l2Lift11 (l2CoordProj 0)
  let T₂ : l2ProdL →L[ℂ] l2ProdK := l2Lift12 (l2CoordProj 0 + l2CoordProj 1)
  let T := blockOp l2ProdK_isTopCompl T₁ T₂ 0 0
  have hT₁_k₀ : T₁ (l2BasisK 0) = l2BasisK 0 := by simp [T₁, l2BasisK]
  have hT₁_k₁ : T₁ (l2BasisK 1) = 0 := by simp [T₁, l2BasisK]
  have hT₂_l₁ : T₂ (l2BasisL 1) = l2BasisK 1 := by simp [T₂, l2BasisK, l2BasisL]
  have hT_ne0 : T ≠ 0 := fun h0 => l2BasisK_ne_zero 0 <| Subtype.ext <| by
    simpa [T, hT₁_k₀] using DFunLike.congr_fun h0 (l2BasisK 0 : WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ)))
  have hLocal : IsLocalBlockRep T l2ProdK l2ProdL := l2Prod_isLocalBlockRep hT_ne0
  have h11 : block11 hLocal.isTopCompl T = T₁ := block11_blockOp l2ProdK_isTopCompl T₁ T₂ 0 0
  have h12 : block12 hLocal.isTopCompl T = T₂ := block12_blockOp l2ProdK_isTopCompl T₁ T₂ 0 0
  have hT_not_idem : ¬ IsIdempotentElem T := fun hidem => l2BasisK_ne_zero 1 <| by
    have h := DFunLike.congr_fun
      (((blockOp_isIdempotentElem_iff l2ProdK_isTopCompl T₁ T₂ 0 0).mp hidem).2.1) (l2BasisL 1)
    simpa [hT₂_l₁, hT₁_k₁] using h.symm
  have hT₁_idem : IsIdempotentElem T₁ := by
    ext k; obtain ⟨x, rfl⟩ := l2ProdEquivK.symm.surjective k
    simpa [T₁] using congrArg l2ProdEquivK.symm
      (DFunLike.congr_fun (isIdempotentElem_l2CoordProj 0).eq x)
  have hT₁_ne0 : T₁ ≠ 0 := fun h0 => l2BasisK_ne_zero 0 (by simpa [h0] using hT₁_k₀.symm)
  have hT₁_ne_id : T₁ ≠ .id ℂ l2ProdK :=
    fun hid => l2BasisK_ne_zero 1 (by simpa [hid] using hT₁_k₁)
  have hkerT₂ : LinearMap.ker (T₂ : l2ProdL →ₗ[ℂ] l2ProdK) ≠ ⊥ :=
    ne_bot_of_mem_ne_zero (show T₂ (l2BasisL 2) = 0 by simp [T₂, l2BasisL]) (l2BasisL_ne_zero 2)
  have hRightAnn : HasNonzeroRightAnnihilator T :=
    (hasNonzeroRightAnnihilator_blockOp_upper_iff l2ProdK_isTopCompl T₁ T₂).mpr
      (Or.inr (Or.inl hkerT₂))
  have hInfRange : LinearMap.range (T₁ : l2ProdK →ₗ[ℂ] l2ProdK) ⊓
      LinearMap.range (T₂ : l2ProdL →ₗ[ℂ] l2ProdK) ≠ ⊥ :=
    ne_bot_of_mem_ne_zero ⟨⟨l2BasisK 0, hT₁_k₀⟩, ⟨l2BasisL 0, by simp [T₂, l2BasisK, l2BasisL]⟩⟩
      (l2BasisK_ne_zero 0)
  have hUnc : Uncountable {PQ : (_ →L[ℂ] _) × (_ →L[ℂ] _) |
      IsIdempotentElem PQ.1 ∧ IsIdempotentElem PQ.2 ∧ PQ.1 * PQ.2 = T} :=
    hLocal.uncountable_factorizations_of_idempotent_block
      ⟨h11 ▸ hT₁_idem, h11 ▸ hT₁_ne_id⟩ (Or.inl (h12 ▸ hkerT₂)) two_le_topDim_l2ProdL
  have hMemPow : T ∈ idempotentPow _ 2 := by
    by_contra hnot
    have : IsEmpty {PQ : (_ →L[ℂ] _) × (_ →L[ℂ] _) |
        IsIdempotentElem PQ.1 ∧ IsIdempotentElem PQ.2 ∧ PQ.1 * PQ.2 = T} :=
      ⟨fun ⟨⟨P, Q⟩, hP, hQ, hPQ⟩ => hnot (mem_idempotentPow_two_iff.mpr ⟨P, Q, hP, hQ, hPQ⟩)⟩
    exact not_uncountable hUnc
  exact ⟨l2ProdK, l2ProdL, T, hLocal, topDim_l2ProdK, topDim_l2ProdL, two_le_topDim_l2ProdL,
    hT_not_idem, hRightAnn, h11 ▸ hT₁_idem, h11 ▸ hT₁_ne0, h11 ▸ hT₁_ne_id, h12 ▸ hkerT₂,
    by simpa [h11, h12] using hInfRange, hMemPow, hUnc⟩

/-- Infinite-dimensional Hilbert benchmark on
`WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)` jointly inhabiting all hypotheses and
conclusions of the invertible-block factorization theorem with a non-idempotent operator `T` and a
non-scalar continuous linear equivalence `D : L ≃L[ℂ] L` satisfying `consistencyC5`. -/
theorem exists_l2Prod_invertible_block_benchmark :
    ∃ (K L : Submodule ℂ (WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)))
      (T : _ →L[ℂ] _) (h : IsLocalBlockRep T K L) (C : K ≃L[ℂ] L) (D : L ≃L[ℂ] L),
      topDim ℂ K = Cardinal.aleph0 ∧ topDim ℂ L = Cardinal.aleph0 ∧ 2 ≤ topDim ℂ L ∧
      ¬ IsIdempotentElem T ∧ HasNonzeroRightAnnihilator T ∧
      block11 h.isTopCompl T ≠ 0 ∧ block11 h.isTopCompl T ≠ .id ℂ K ∧
      (∀ c : ℂ, D.toContinuousLinearMap ≠ c • .id ℂ L) ∧
      consistencyC5 (block11 h.isTopCompl T) (block12 h.isTopCompl T) C.symm D.symm ∧
      T ∈ idempotentPow _ 2 ∧ Uncountable {PQ : (_ →L[ℂ] _) × (_ →L[ℂ] _) |
        IsIdempotentElem PQ.1 ∧ IsIdempotentElem PQ.2 ∧ PQ.1 * PQ.2 = T} := by
  let C : l2ProdK ≃L[ℂ] l2ProdL := l2ProdEquivK.trans l2ProdEquivL.symm
  have hP0 : ∀ x, l2CoordProj 0 (l2CoordProj 0 x) = l2CoordProj 0 x :=
    DFunLike.congr_fun (isIdempotentElem_l2CoordProj 0).eq
  let D₀ : ℓ²(ℕ, ℂ) ≃L[ℂ] ℓ²(ℕ, ℂ) := ContinuousLinearEquiv.equivOfInverse
    (.id ℂ ℓ²(ℕ, ℂ) + l2CoordProj 0) (.id ℂ ℓ²(ℕ, ℂ) - (2⁻¹ : ℂ) • l2CoordProj 0)
    (fun x => by
      simp only [add_apply, sub_apply, smul_apply, id_apply, map_add, hP0]
      have hhalf : l2CoordProj 0 x - (2⁻¹ : ℂ) • l2CoordProj 0 x = (2⁻¹ : ℂ) • l2CoordProj 0 x := by
        nth_rw 1 [← one_smul ℂ (l2CoordProj 0 x)]; rw [← sub_smul]; norm_num
      rw [hhalf, sub_add_cancel])
    (fun x => by
      simp only [add_apply, sub_apply, smul_apply, id_apply, map_sub, map_smul, hP0]
      rw [← two_smul ℂ (l2CoordProj 0 x), smul_smul]; norm_num)
  let D : l2ProdL ≃L[ℂ] l2ProdL := l2ProdEquivL.trans (D₀.trans l2ProdEquivL.symm)
  have hD_nonscalar : ∀ c : ℂ, D.toContinuousLinearMap ≠ c • .id ℂ l2ProdL := fun c hc => by
    have hc0 := congrArg (fun v : ℓ²(ℕ, ℂ) => v 0)
      (congrArg l2ProdEquivL (DFunLike.congr_fun hc (l2BasisL 0)))
    have hc1 := congrArg (fun v : ℓ²(ℕ, ℂ) => v 1)
      (congrArg l2ProdEquivL (DFunLike.congr_fun hc (l2BasisL 1)))
    simp [D, D₀, l2BasisL, lp.single_apply] at hc0 hc1; norm_num [← hc1] at hc0
  let T₁ : l2ProdK →L[ℂ] l2ProdK := l2Lift11 ((2 : ℂ) • l2CoordProj 0)
  let T₂ : l2ProdL →L[ℂ] l2ProdK := T₁ ∘L C.symm.toContinuousLinearMap ∘L D.toContinuousLinearMap
  let T := blockOp l2ProdK_isTopCompl T₁ T₂ 0 0
  have hT₁_k₀ : T₁ (l2BasisK 0) = (2 : ℂ) • l2BasisK 0 := by simp [T₁, l2BasisK]
  have hT₁_k₁ : T₁ (l2BasisK 1) = 0 := by simp [T₁, l2BasisK]
  have hT_k₀ : T (l2BasisK 0 : WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ))) =
      (2 : ℂ) • (l2BasisK 0 : WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ))) := by simp [T, hT₁_k₀]
  have hT_ne0 : T ≠ 0 := fun h0 => l2BasisK_ne_zero 0 <| Subtype.ext <| (smul_eq_zero.mp
    (hT_k₀.symm.trans (by simp [h0] : T (l2BasisK 0 : _) = 0))).resolve_left two_ne_zero
  have hLocal : IsLocalBlockRep T l2ProdK l2ProdL := l2Prod_isLocalBlockRep hT_ne0
  have h11 : block11 hLocal.isTopCompl T = T₁ := block11_blockOp l2ProdK_isTopCompl T₁ T₂ 0 0
  have h12 : block12 hLocal.isTopCompl T = T₂ := block12_blockOp l2ProdK_isTopCompl T₁ T₂ 0 0
  have hT_not_idem : ¬ IsIdempotentElem T := fun hidem => by
    have h := DFunLike.congr_fun hidem.eq (l2BasisK 0 : WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ)))
    change T (T (l2BasisK 0 : _)) = T (l2BasisK 0 : _) at h
    rw [hT_k₀, map_smul, hT_k₀, smul_smul] at h
    have hsc := smul_left_injective ℂ (fun hk => l2BasisK_ne_zero 0 (Subtype.ext hk)) h
    norm_num at hsc
  have hkerT₁ : LinearMap.ker (T₁ : l2ProdK →ₗ[ℂ] l2ProdK) ≠ ⊥ :=
    ne_bot_of_mem_ne_zero (show T₁ (l2BasisK 1) = 0 from hT₁_k₁) (l2BasisK_ne_zero 1)
  have hT₁_ne0 : T₁ ≠ 0 := fun h0 => l2BasisK_ne_zero 0 <| (smul_eq_zero.mp
    (hT₁_k₀.symm.trans (by simp [h0] : T₁ (l2BasisK 0) = 0))).resolve_left two_ne_zero
  have hT₁_ne_id : T₁ ≠ .id ℂ l2ProdK :=
    fun hid => l2BasisK_ne_zero 1 (by simpa [hid] using hT₁_k₁)
  have hC5 : consistencyC5 T₁ T₂ C.symm D.symm := by rw [consistencyC5_iff]; ext l; simp [T₂]
  have hC5_bij : (block11 hLocal.isTopCompl T : l2ProdK →ₗ[ℂ] l2ProdK).comp
        (LinearEquiv.ofBijective (C.toContinuousLinearMap : l2ProdK →ₗ[ℂ] l2ProdL)
          C.bijective).symm.toLinearMap =
      (block12 hLocal.isTopCompl T : l2ProdL →ₗ[ℂ] l2ProdK).comp
        (LinearEquiv.ofBijective (D.toContinuousLinearMap : l2ProdL →ₗ[ℂ] l2ProdL)
          D.bijective).symm.toLinearMap :=
    LinearMap.ext fun l => by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe,
        comp_apply, ContinuousLinearEquiv.coe_coe, ofBijective_symm_apply, h11, h12] using
        DFunLike.congr_fun (consistencyC5_iff.mp hC5) l
  have hUnc : Uncountable {PQ : (_ →L[ℂ] _) × (_ →L[ℂ] _) |
      IsIdempotentElem PQ.1 ∧ IsIdempotentElem PQ.2 ∧ PQ.1 * PQ.2 = T} :=
    hLocal.uncountable_factorizations_of_invertible_blocks_bijective
      C.bijective D.bijective hC5_bij two_le_topDim_l2ProdL
  exact ⟨l2ProdK, l2ProdL, T, hLocal, C, D, topDim_l2ProdK, topDim_l2ProdL, two_le_topDim_l2ProdL,
    hT_not_idem,
    (hasNonzeroRightAnnihilator_blockOp_upper_iff l2ProdK_isTopCompl T₁ T₂).mpr (Or.inl hkerT₁),
    h11 ▸ hT₁_ne0, h11 ▸ hT₁_ne_id, hD_nonscalar, by simpa [h11, h12] using hC5,
    (invertible_blocks_factorization_equiv l2ProdK_isTopCompl C D hC5).2.2.2.2.2, hUnc⟩

end InfiniteDimBenchmarks

end Papers.arxiv_2411_10118
