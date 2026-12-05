module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Gorbunov, Nikolay Yudin, Vera
   Soboleva, Aibek Alanov, Alexey Naumov, Maxim Rakhuba, "Group and Shuffle: Efficient
   Structured Orthogonal Parametrization", arXiv:2406.10019 (v1),
   https://arxiv.org/abs/2406.10019. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2406_10019.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Higher-Order $\mathcal{GS}$ Matrices, Monarch Comparison, and Density Bounds

This module formalizes higher-order Group-and-Shuffle ($\mathcal{GS}$) matrix factorizations, the
structural comparison with Monarch and order-$p$ Monarch matrices, and the sharp density
characterization of $\mathcal{GS}$ products from `arXiv:2406.10019v1`, all under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2406.10019».HigherGSPermChain`, `Papers.«arxiv-2406.10019».HigherGSChain`,
  `Papers.«arxiv-2406.10019».higherGSProd`, `Papers.«arxiv-2406.10019».InHigherGSClass`:
  general heterogeneous higher-order $\mathcal{GS}$ factorizations
  $P_{m+1} \prod_{i=m}^1 (B_i P_i)$ and orthogonality from orthogonal blocks.
- `Papers.«arxiv-2406.10019».higherGSUniformProd`,
  `Papers.«arxiv-2406.10019».InHigherGSUniformClass`,
  `Papers.«arxiv-2406.10019».permutedBlockProd`: uniform square higher-order $\mathcal{GS}$
  products with $r$ blocks of size $b \times b$ and permuted block-diagonal factor products.
- `Papers.«arxiv-2406.10019».IsMonarchMatrix`,
  `Papers.«arxiv-2406.10019».isMonarchMatrix_iff_inGSClass`,
  `Papers.«arxiv-2406.10019».monarch_block_rank_le_one`,
  `Papers.«arxiv-2406.10019».monarch_square_block_constraint`,
  `Papers.«arxiv-2406.10019».gsClass_separates_monarch`,
  `Papers.«arxiv-2406.10019».orderPMonarch_mem_inHigherGSUniformClass`: Monarch and order-$p$
  Monarch matrices as subclasses of $\mathcal{GS}$, together with explicit separations.
- `Papers.«arxiv-2406.10019».IsDenseMatrix`, `Papers.«arxiv-2406.10019».th_m_sufficiency`,
  `Papers.«arxiv-2406.10019».th_m_sufficiency_permMatrix`,
  `Papers.«arxiv-2406.10019».th_m_lower_bound`,
  `Papers.«arxiv-2406.10019».th_m_zero_blocks_counterexample`,
  `Papers.«arxiv-2406.10019».boft_vs_gs_1024`: density sufficiency at $m = 1 + \lceil \log_b r
  \rceil$, repaired column-support lower bound ($b^m < b r$ nonzero entries per column), explicit
  refutation of the literal "zero blocks" wording in the source theorem, and the $1024 \times 1024$
  BOFT vs. $\mathcal{GS}$ parameter-count comparison.

## Source correspondence

- Section 5 (`arxiv.tex:346-365`): `HigherGSPermChain`, `HigherGSChain`, `higherGSProd`,
  `InHigherGSClass`, `higherGSProd_mem_orthogonalGroup` (Remark 1),
  `inHigherGSUniformClass_iff_permutedBlockProd` (Remark 2).
- Appendix C (`\label{sec:comp_monarch}`, `arxiv.tex:698-716`): `IsMonarchMatrix`,
  `isMonarchMatrix_mem_inGSClass`, `isMonarchMatrix_iff_inGSClass`, `monarch_block_rank_le_one`,
  `monarch_square_block_constraint`, `gsClass_separates_monarch`,
  `orderPMonarch_mem_inHigherGSUniformClass`.
- Section 5.2 and Appendix D (`\label{sec:comp_boft}`, `th:m`, `\label{appx:th_m}`,
  `arxiv.tex:403-415`, `718-760`): `IsDenseMatrix`, `th_m_sufficiency`,
  `th_m_sufficiency_permMatrix`, `th_m_lower_bound`, `th_m_zero_blocks_counterexample`,
  `boft_vs_gs_1024`.
-/

public section

namespace Papers.arxiv_2406_10019

open scoped Matrix

/-! ### Section 5: Higher-Order $\mathcal{GS}(P_{m+1}, \dots, P_1)$ Class -/

section HigherOrderGS

/-- Dimension-compatible chain specifying a higher-order $\mathcal{GS}$ permutation signature
$P_{m+1}, \dots, P_1$ together with block counts `k` and block dimensions `b₁ × b₂`. -/
inductive HigherGSPermChain : ℕ → ℕ → Type where
  | base {d : ℕ} (P_top : Matrix (Fin d) (Fin d) ℝ) : HigherGSPermChain d d
  | step {d mid : ℕ} (rest : HigherGSPermChain d mid) (k b₁ b₂ : ℕ) (hmid : mid = k * b₁)
      (P : Matrix (Fin (k * b₂)) (Fin (k * b₂)) ℝ) : HigherGSPermChain d (k * b₂)

/-- Realized higher-order $\mathcal{GS}$ factorization chain storing both the permutation matrices
and the block families `(B_m, ..., B_1)`. -/
inductive HigherGSChain : ℕ → ℕ → Type where
  | base {d : ℕ} (P_top : Matrix (Fin d) (Fin d) ℝ) : HigherGSChain d d
  | step {d mid : ℕ} (rest : HigherGSChain d mid) (k b₁ b₂ : ℕ) (hmid : mid = k * b₁)
      (B : Fin k → Matrix (Fin b₁) (Fin b₂) ℝ)
      (P : Matrix (Fin (k * b₂)) (Fin (k * b₂)) ℝ) : HigherGSChain d (k * b₂)

/-- Underlying permutation chain of a `HigherGSChain`. -/
def HigherGSChain.toPermChain : {d n : ℕ} → HigherGSChain d n → HigherGSPermChain d n
  | _, _, .base P_top => .base P_top
  | _, _, .step rest k b₁ b₂ hmid _ P => .step rest.toPermChain k b₁ b₂ hmid P

@[simp]
theorem HigherGSChain.toPermChain_base {d : ℕ} (P_top : Matrix (Fin d) (Fin d) ℝ) :
    (HigherGSChain.base P_top).toPermChain = .base P_top := by
  simp only [HigherGSChain.toPermChain]

@[simp]
theorem HigherGSChain.toPermChain_step {d mid : ℕ} (rest : HigherGSChain d mid) (k b₁ b₂ : ℕ)
    (hmid : mid = k * b₁) (B : Fin k → Matrix (Fin b₁) (Fin b₂) ℝ)
    (P : Matrix (Fin (k * b₂)) (Fin (k * b₂)) ℝ) :
    (HigherGSChain.step rest k b₁ b₂ hmid B P).toPermChain =
      .step rest.toPermChain k b₁ b₂ hmid P := by
  simp only [HigherGSChain.toPermChain]

/-- Evaluates the higher-order $\mathcal{GS}$ matrix $P_{m+1} \prod_{i=m}^1 (B_i P_i)$. -/
def higherGSProd : {d n : ℕ} → HigherGSChain d n → Matrix (Fin d) (Fin n) ℝ
  | _, _, .base P_top => P_top
  | _, _, .step rest _ _ _ hmid B P =>
      higherGSProd rest * ((blockDiagMatrix B).submatrix (Fin.cast hmid) id * P)

@[simp]
theorem higherGSProd_base {d : ℕ} (P_top : Matrix (Fin d) (Fin d) ℝ) :
    higherGSProd (.base P_top) = P_top := by
  simp only [higherGSProd]

@[simp]
theorem higherGSProd_step {d mid : ℕ} (rest : HigherGSChain d mid) (k b₁ b₂ : ℕ)
    (hmid : mid = k * b₁) (B : Fin k → Matrix (Fin b₁) (Fin b₂) ℝ)
    (P : Matrix (Fin (k * b₂)) (Fin (k * b₂)) ℝ) :
    higherGSProd (.step rest k b₁ b₂ hmid B P) =
      higherGSProd rest * ((blockDiagMatrix B).submatrix (Fin.cast hmid) id * P) := by
  simp only [higherGSProd]

/-- Predicate asserting that every matrix in `S : HigherGSPermChain d n` is a permutation matrix. -/
def HigherGSPermChain.AllPermMatrices : {d n : ℕ} → HigherGSPermChain d n → Prop
  | _, _, .base P_top => P_top.IsPermutationMatrix
  | _, _, .step rest _ _ _ _ P => rest.AllPermMatrices ∧ P.IsPermutationMatrix

@[simp]
theorem HigherGSPermChain.allPermMatrices_base {d : ℕ} (P_top : Matrix (Fin d) (Fin d) ℝ) :
    (HigherGSPermChain.base P_top).AllPermMatrices ↔ P_top.IsPermutationMatrix := by
  simp only [HigherGSPermChain.AllPermMatrices]

@[simp]
theorem HigherGSPermChain.allPermMatrices_step {d mid : ℕ} (rest : HigherGSPermChain d mid)
    (k b₁ b₂ : ℕ) (hmid : mid = k * b₁) (P : Matrix (Fin (k * b₂)) (Fin (k * b₂)) ℝ) :
    (HigherGSPermChain.step rest k b₁ b₂ hmid P).AllPermMatrices ↔
      rest.AllPermMatrices ∧ P.IsPermutationMatrix := by
  simp only [HigherGSPermChain.AllPermMatrices]

/-- Membership in the higher-order $\mathcal{GS}(P_{m+1}, \dots, P_1)$ class determined by `S`. -/
def InHigherGSClass {d n : ℕ} (S : HigherGSPermChain d n) (A : Matrix (Fin d) (Fin n) ℝ) :
    Prop :=
  S.AllPermMatrices ∧ ∃ C : HigherGSChain d n, C.toPermChain = S ∧ A = higherGSProd C

/-- Definitional unfolding of `InHigherGSClass`. -/
theorem inHigherGSClass_def {d n : ℕ} (S : HigherGSPermChain d n)
    (A : Matrix (Fin d) (Fin n) ℝ) :
    InHigherGSClass S A ↔
      S.AllPermMatrices ∧ ∃ C : HigherGSChain d n, C.toPermChain = S ∧ A = higherGSProd C := by
  rfl

private def HigherGSPermChain.depth : {d n : ℕ} → HigherGSPermChain d n → ℕ
  | _, _, .base _ => 0
  | _, _, .step rest _ _ _ _ _ => rest.depth + 1

private lemma permChain_proj_eq_of_heq {α : Type} (f : ∀ {d n : ℕ}, HigherGSPermChain d n → α)
    {d₁ n₁ d₂ n₂ : ℕ} {S₁ : HigherGSPermChain d₁ n₁} {S₂ : HigherGSPermChain d₂ n₂}
    (hd : d₁ = d₂) (hn : n₁ = n₂) (h : HEq S₁ S₂) : f S₁ = f S₂ := by
  subst hd hn; cases h; rfl

private def HigherGSPermChain.twoStepDims :
    {d n : ℕ} → HigherGSPermChain d n → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | _, _, .step (.step (.base _) kL bL₁ bL₂ _ _) kR bR₁ bR₂ _ _ =>
      (kL, bL₁, bL₂, kR, bR₁, bR₂)
  | _, _, _ => (0, 0, 0, 0, 0, 0)

private lemma higherGSChain_two_step_aux :
    ∀ {d n : ℕ} (C : HigherGSChain d n) {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ}
      {hs : kL * bL₂ = kR * bR₁}
      {P_L : Matrix (Fin (kL * bL₁)) (Fin (kL * bL₁)) ℝ}
      {P : Matrix (Fin (kL * bL₂)) (Fin (kL * bL₂)) ℝ}
      {P_R : Matrix (Fin (kR * bR₂)) (Fin (kR * bR₂)) ℝ},
      d = kL * bL₁ → n = kR * bR₂ →
      HEq C.toPermChain
        (HigherGSPermChain.step (.step (.base P_L) kL bL₁ bL₂ rfl P) kR bR₁ bR₂ hs P_R) →
      ∃ (L : Fin kL → Matrix (Fin bL₁) (Fin bL₂) ℝ)
        (R : Fin kR → Matrix (Fin bR₁) (Fin bR₂) ℝ),
        HEq (higherGSProd C)
          (P_L * (blockDiagMatrix L * P * (blockDiagMatrix R).submatrix (Fin.cast hs) id) *
            P_R)
  | _, _, .base _, _, _, _, _, _, _, _, _, _, _, hd, hn, hchain => by
    have hdep := permChain_proj_eq_of_heq HigherGSPermChain.depth hd hn hchain
    simp [HigherGSPermChain.depth] at hdep
  | _, _, .step (.base _) _ _ _ _ _ _, _, _, _, _, _, _, _, _, _, _, hd, hn, hchain => by
    have hdep := permChain_proj_eq_of_heq HigherGSPermChain.depth hd hn hchain
    simp [HigherGSPermChain.depth] at hdep
  | _, _, .step (.step (.step _ _ _ _ _ _ _) _ _ _ _ _ _) _ _ _ _ _ _,
      _, _, _, _, _, _, _, _, _, _, hd, hn, hchain => by
    have hdep := permChain_proj_eq_of_heq HigherGSPermChain.depth hd hn hchain
    simp [HigherGSPermChain.depth] at hdep
  | _, _, .step (.step (.base P_L') kL' bL₁' bL₂' hrfl L P') kR' bR₁' bR₂' hs' R P_R',
      kL, kR, bL₁, bL₂, bR₁, bR₂, hs, P_L, P, P_R, hd, hn, hchain => by
    have hdims := permChain_proj_eq_of_heq HigherGSPermChain.twoStepDims hd hn hchain
    simp only [HigherGSChain.toPermChain_step, HigherGSChain.toPermChain_base,
      HigherGSPermChain.twoStepDims, Prod.mk.injEq] at hdims
    rcases hdims with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    subst hrfl
    simp only [HigherGSChain.toPermChain_step,
      HigherGSChain.toPermChain_base, heq_eq_eq] at hchain
    cases hchain
    refine ⟨L, R, ?_⟩
    rw [higherGSProd_step, higherGSProd_step, higherGSProd_base]
    have hLsub : (blockDiagMatrix L).submatrix (Fin.cast rfl) id = blockDiagMatrix L := rfl
    rw [hLsub]
    simp only [Matrix.mul_assoc, heq_eq_eq]

/-- The two-layer specialization of `InHigherGSClass` coincides with `InGSClass`. -/
theorem inGSClass_iff_inHigherGSClass {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (P_L : Matrix (Fin (kL * bL₁)) (Fin (kL * bL₁)) ℝ)
    (P : Matrix (Fin (kL * bL₂)) (Fin (kL * bL₂)) ℝ)
    (P_R : Matrix (Fin (kR * bR₂)) (Fin (kR * bR₂)) ℝ)
    (A : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ) :
    InGSClass kL kR bL₁ bL₂ bR₁ bR₂ hs P_L P P_R A ↔
      InHigherGSClass (.step (.step (.base P_L) kL bL₁ bL₂ rfl P) kR bR₁ bR₂ hs P_R) A := by
  rw [inGSClass_def, inHigherGSClass_def, HigherGSPermChain.allPermMatrices_step,
    HigherGSPermChain.allPermMatrices_step, HigherGSPermChain.allPermMatrices_base]
  constructor
  · rintro ⟨hPL, hP, hPR, L, R, hA⟩
    refine ⟨⟨⟨hPL, hP⟩, hPR⟩,
      .step (.step (.base P_L) kL bL₁ bL₂ rfl L P) kR bR₁ bR₂ hs R P_R, by simp, ?_⟩
    rw [hA, higherGSProd_step, higherGSProd_step, higherGSProd_base]
    have hLsub : (blockDiagMatrix L).submatrix (Fin.cast rfl) id = blockDiagMatrix L := rfl
    rw [hLsub]
    simp only [Matrix.mul_assoc]
  · rintro ⟨⟨⟨hPL, hP⟩, hPR⟩, C, hchain, hA⟩
    obtain ⟨L, R, hprod⟩ := higherGSChain_two_step_aux C rfl rfl (heq_of_eq hchain)
    exact ⟨hPL, hP, hPR, L, R, hA.trans (eq_of_heq hprod)⟩

/-- Predicate asserting that every block matrix in a `HigherGSChain` has square orthogonal
blocks. -/
def HigherGSChain.IsOrthogonalBlocks : {d n : ℕ} → HigherGSChain d n → Prop
  | _, _, .base _ => True
  | _, _, .step rest _ b₁ b₂ _ B _ =>
      rest.IsOrthogonalBlocks ∧
        ∃ hb : b₁ = b₂,
          ∀ j, (B j).reindex (finCongr hb) (Equiv.refl (Fin b₂)) ∈
            Matrix.orthogonalGroup (Fin b₂) ℝ

@[simp]
theorem HigherGSChain.isOrthogonalBlocks_base {d : ℕ} (P_top : Matrix (Fin d) (Fin d) ℝ) :
    (HigherGSChain.base P_top).IsOrthogonalBlocks ↔ True := by
  simp only [HigherGSChain.IsOrthogonalBlocks]

@[simp]
theorem HigherGSChain.isOrthogonalBlocks_step {d mid : ℕ} (rest : HigherGSChain d mid)
    (k b₁ b₂ : ℕ) (hmid : mid = k * b₁) (B : Fin k → Matrix (Fin b₁) (Fin b₂) ℝ)
    (P : Matrix (Fin (k * b₂)) (Fin (k * b₂)) ℝ) :
    (HigherGSChain.step rest k b₁ b₂ hmid B P).IsOrthogonalBlocks ↔
      rest.IsOrthogonalBlocks ∧
        ∃ hb : b₁ = b₂,
          ∀ j, (B j).reindex (finCongr hb) (Equiv.refl (Fin b₂)) ∈
            Matrix.orthogonalGroup (Fin b₂) ℝ := by
  simp only [HigherGSChain.IsOrthogonalBlocks]

private lemma isPermutationMatrix_isometric {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsPermutationMatrix) : P * Pᵀ = 1 ∧ Pᵀ * P = 1 := by
  rcases (isPermutationMatrix_iff_exists_permMat P).mp hP with ⟨σ, rfl⟩
  have hmem := permMat_mem_orthogonalGroup σ
  exact ⟨(Matrix.mem_orthogonalGroup_iff _ ℝ).mp hmem,
    (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hmem⟩

private lemma isometric_mul {a b c : ℕ} {U : Matrix (Fin a) (Fin b) ℝ}
    {V : Matrix (Fin b) (Fin c) ℝ} (hU : U * Uᵀ = 1 ∧ Uᵀ * U = 1)
    (hV : V * Vᵀ = 1 ∧ Vᵀ * V = 1) :
    (U * V) * (U * V)ᵀ = 1 ∧ (U * V)ᵀ * (U * V) = 1 := by
  constructor
  · calc (U * V) * (U * V)ᵀ = U * (V * Vᵀ) * Uᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [hV.1, Matrix.mul_one]
      _ = 1 := hU.1
  · calc (U * V)ᵀ * (U * V) = Vᵀ * (Uᵀ * U) * V := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Vᵀ * V := by rw [hU.2, Matrix.mul_one]
      _ = 1 := hV.2

private lemma blockDiagSubmatrix_isometric {k b₁ b₂ mid : ℕ} (hmid : mid = k * b₁)
    (hb : b₁ = b₂) {B : Fin k → Matrix (Fin b₁) (Fin b₂) ℝ}
    (hB : ∀ j, (B j).reindex (finCongr hb) (Equiv.refl (Fin b₂)) ∈
      Matrix.orthogonalGroup (Fin b₂) ℝ) :
    let M := (blockDiagMatrix B).submatrix (Fin.cast hmid) id
    M * Mᵀ = 1 ∧ Mᵀ * M = 1 := by
  subst hb
  intro M
  have hB' : ∀ j, B j ∈ Matrix.orthogonalGroup (Fin b₁) ℝ := by
    intro j
    simpa [Matrix.reindex_apply] using hB j
  have hdiag : blockDiagMatrix B ∈ Matrix.orthogonalGroup (Fin (k * b₁)) ℝ :=
    blockDiagMatrix_mem_orthogonalGroup hB'
  have h1 : blockDiagMatrix B * (blockDiagMatrix B)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ ℝ).mp hdiag
  have h2 : (blockDiagMatrix B)ᵀ * blockDiagMatrix B = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hdiag
  constructor
  · ext i j
    have hrow : (M * Mᵀ) i j =
        (blockDiagMatrix B * (blockDiagMatrix B)ᵀ) (Fin.cast hmid i) (Fin.cast hmid j) := by
      simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    rw [hrow, h1, Matrix.one_apply, Matrix.one_apply]
    simp [Fin.ext_iff]
  · ext i j
    have hcol : (Mᵀ * M) i j =
        ∑ t : Fin mid, (blockDiagMatrix B)ᵀ i (Fin.cast hmid t) *
          blockDiagMatrix B (Fin.cast hmid t) j := by
      simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    have hsum := Fintype.sum_equiv (finCongr hmid)
      (fun t : Fin mid ↦
        (blockDiagMatrix B)ᵀ i (Fin.cast hmid t) * blockDiagMatrix B (Fin.cast hmid t) j)
      (fun s : Fin (k * b₁) ↦ (blockDiagMatrix B)ᵀ i s * blockDiagMatrix B s j)
      (fun _ ↦ rfl)
    rw [hcol, hsum, ← Matrix.mul_apply, h2]

private lemma higherGSProd_isometric : {d n : ℕ} → (C : HigherGSChain d n) →
    C.toPermChain.AllPermMatrices → C.IsOrthogonalBlocks →
    higherGSProd C * (higherGSProd C)ᵀ = 1 ∧ (higherGSProd C)ᵀ * higherGSProd C = 1
  | _, _, .base P_top, hP, _ => by
    rw [HigherGSChain.toPermChain_base, HigherGSPermChain.allPermMatrices_base] at hP
    rw [higherGSProd_base]
    exact isPermutationMatrix_isometric hP
  | _, _, .step rest k b₁ b₂ hmid B P, hP, hB => by
    rw [HigherGSChain.toPermChain_step, HigherGSPermChain.allPermMatrices_step] at hP
    rw [HigherGSChain.isOrthogonalBlocks_step] at hB
    rw [higherGSProd_step]
    exact isometric_mul (higherGSProd_isometric rest hP.1 hB.1)
      (isometric_mul (blockDiagSubmatrix_isometric hmid hB.2.1 hB.2.2)
        (isPermutationMatrix_isometric hP.2))

/-- If every permutation matrix in `C.toPermChain` is a permutation matrix and every block in `C`
is square orthogonal, then `higherGSProd C` lies in `Matrix.orthogonalGroup (Fin d) ℝ`. -/
theorem higherGSProd_mem_orthogonalGroup {d : ℕ} (C : HigherGSChain d d)
    (hP : C.toPermChain.AllPermMatrices) (hB : C.IsOrthogonalBlocks) :
    higherGSProd C ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
  (Matrix.mem_orthogonalGroup_iff _ ℝ).mpr (higherGSProd_isometric C hP hB).1

/-- Uniform square higher-order $\mathcal{GS}$ product
$P_{m+1} \prod_{i=m}^1 (B_i P_i)$ with `r` blocks of size `b × b` per layer. -/
def higherGSUniformProd (r b : ℕ) :
    (m : ℕ) → (Fin (m + 1) → Matrix (Fin (r * b)) (Fin (r * b)) ℝ) →
    (Fin m → Fin r → Matrix (Fin b) (Fin b) ℝ) →
    Matrix (Fin (r * b)) (Fin (r * b)) ℝ
  | 0, P, _ => P 0
  | m + 1, P, B =>
      P (Fin.last (m + 1)) * blockDiagMatrix (B (Fin.last m)) *
        higherGSUniformProd r b m (fun i ↦ P i.castSucc) (fun i ↦ B i.castSucc)

@[simp]
theorem higherGSUniformProd_zero (r b : ℕ)
    (P : Fin 1 → Matrix (Fin (r * b)) (Fin (r * b)) ℝ)
    (B : Fin 0 → Fin r → Matrix (Fin b) (Fin b) ℝ) :
    higherGSUniformProd r b 0 P B = P 0 := by rfl

@[simp]
theorem higherGSUniformProd_succ (r b m : ℕ)
    (P : Fin (m + 2) → Matrix (Fin (r * b)) (Fin (r * b)) ℝ)
    (B : Fin (m + 1) → Fin r → Matrix (Fin b) (Fin b) ℝ) :
    higherGSUniformProd r b (m + 1) P B =
      P (Fin.last (m + 1)) * blockDiagMatrix (B (Fin.last m)) *
        higherGSUniformProd r b m (fun i ↦ P i.castSucc) (fun i ↦ B i.castSucc) := by rfl

/-- Membership in the uniform square higher-order $\mathcal{GS}$ class with `r` blocks of size
`b × b`. -/
def InHigherGSUniformClass (m r b : ℕ)
    (P : Fin (m + 1) → Matrix (Fin (r * b)) (Fin (r * b)) ℝ)
    (A : Matrix (Fin (r * b)) (Fin (r * b)) ℝ) : Prop :=
  (∀ i, (P i).IsPermutationMatrix) ∧ ∃ B, A = higherGSUniformProd r b m P B

/-- Definitional unfolding of `InHigherGSUniformClass`. -/
theorem inHigherGSUniformClass_def (m r b : ℕ)
    (P : Fin (m + 1) → Matrix (Fin (r * b)) (Fin (r * b)) ℝ)
    (A : Matrix (Fin (r * b)) (Fin (r * b)) ℝ) :
    InHigherGSUniformClass m r b P A ↔
      (∀ i, (P i).IsPermutationMatrix) ∧ ∃ B, A = higherGSUniformProd r b m P B := by rfl

private lemma higherGSUniformProd_eq_snoc (r b : ℕ) :
    (m : ℕ) → (P : Fin (m + 2) → Matrix (Fin (r * b)) (Fin (r * b)) ℝ) →
    (B : Fin (m + 1) → Fin r → Matrix (Fin b) (Fin b) ℝ) →
    higherGSUniformProd r b (m + 1) P B =
      higherGSUniformProd r b m (fun i ↦ P i.succ) (fun i ↦ B i.succ) *
        (blockDiagMatrix (B 0) * P 0)
  | 0, P, B => by
    rw [higherGSUniformProd_succ, higherGSUniformProd_zero, higherGSUniformProd_zero,
      Fin.last_zero]
    rw [show Fin.last 1 = (0 : Fin 1).succ from rfl,
      show Fin.castSucc (0 : Fin 1) = (0 : Fin 2) from rfl, Matrix.mul_assoc]
  | m + 1, P, B => by
    have ih := higherGSUniformProd_eq_snoc r b m (fun i ↦ P i.castSucc) (fun i ↦ B i.castSucc)
    rw [higherGSUniformProd_succ, ih, higherGSUniformProd_succ]
    have hP_last : (Fin.last (m + 1)).succ = Fin.last (m + 2) := rfl
    have hB_last : (Fin.last m).succ = Fin.last (m + 1) := rfl
    have hP_mid : (fun i : Fin (m + 1) ↦ P i.castSucc.succ) = fun i ↦ P i.succ.castSucc :=
      rfl
    have hB_mid : (fun i : Fin m ↦ B i.castSucc.succ) = fun i ↦ B i.succ.castSucc := rfl
    have hP0 : (0 : Fin (m + 2)).castSucc = (0 : Fin (m + 3)) := rfl
    have hB0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    rw [hP_last, hB_last, hP_mid, hB_mid, hP0, hB0]
    simp only [Matrix.mul_assoc]

/-- Canonical `HigherGSPermChain` representing the uniform product `higherGSUniformProd`. -/
def higherGSUniformPermChain (r b : ℕ) :
    (m : ℕ) → (Fin (m + 1) → Matrix (Fin (r * b)) (Fin (r * b)) ℝ) →
    HigherGSPermChain (r * b) (r * b)
  | 0, P => .base (P 0)
  | m + 1, P => .step (higherGSUniformPermChain r b m fun i ↦ P i.succ) r b b rfl (P 0)

private lemma higherGSUniformPermChain_zero (r b : ℕ)
    (P : Fin 1 → Matrix (Fin (r * b)) (Fin (r * b)) ℝ) :
    higherGSUniformPermChain r b 0 P = .base (P 0) := by rfl

private lemma higherGSUniformPermChain_succ (r b m : ℕ)
    (P : Fin (m + 2) → Matrix (Fin (r * b)) (Fin (r * b)) ℝ) :
    higherGSUniformPermChain r b (m + 1) P =
      .step (higherGSUniformPermChain r b m fun i ↦ P i.succ) r b b rfl (P 0) := by rfl

private def higherGSUniformChain (r b : ℕ) :
    (m : ℕ) → (Fin (m + 1) → Matrix (Fin (r * b)) (Fin (r * b)) ℝ) →
    (Fin m → Fin r → Matrix (Fin b) (Fin b) ℝ) →
    HigherGSChain (r * b) (r * b)
  | 0, P, _ => .base (P 0)
  | m + 1, P, B =>
      .step (higherGSUniformChain r b m (fun i ↦ P i.succ) (fun i ↦ B i.succ))
        r b b rfl (B 0) (P 0)

private lemma higherGSUniformChain_zero (r b : ℕ)
    (P : Fin 1 → Matrix (Fin (r * b)) (Fin (r * b)) ℝ)
    (B : Fin 0 → Fin r → Matrix (Fin b) (Fin b) ℝ) :
    higherGSUniformChain r b 0 P B = .base (P 0) := by rfl

private lemma higherGSUniformChain_succ (r b m : ℕ)
    (P : Fin (m + 2) → Matrix (Fin (r * b)) (Fin (r * b)) ℝ)
    (B : Fin (m + 1) → Fin r → Matrix (Fin b) (Fin b) ℝ) :
    higherGSUniformChain r b (m + 1) P B =
      .step (higherGSUniformChain r b m (fun i ↦ P i.succ) (fun i ↦ B i.succ))
        r b b rfl (B 0) (P 0) := by rfl

private lemma higherGSUniformChain_toPermChain (r b : ℕ) :
    (m : ℕ) → (P : Fin (m + 1) → Matrix (Fin (r * b)) (Fin (r * b)) ℝ) →
    (B : Fin m → Fin r → Matrix (Fin b) (Fin b) ℝ) →
    (higherGSUniformChain r b m P B).toPermChain = higherGSUniformPermChain r b m P
  | 0, P, B => by
      rw [higherGSUniformChain_zero, higherGSUniformPermChain_zero,
        HigherGSChain.toPermChain_base]
  | m + 1, P, B => by
    rw [higherGSUniformChain_succ, higherGSUniformPermChain_succ, HigherGSChain.toPermChain_step,
      higherGSUniformChain_toPermChain r b m]

private lemma higherGSUniformProd_eq_higherGSProd (r b : ℕ) :
    (m : ℕ) → (P : Fin (m + 1) → Matrix (Fin (r * b)) (Fin (r * b)) ℝ) →
    (B : Fin m → Fin r → Matrix (Fin b) (Fin b) ℝ) →
    higherGSUniformProd r b m P B = higherGSProd (higherGSUniformChain r b m P B)
  | 0, P, B => by rw [higherGSUniformProd_zero, higherGSUniformChain_zero, higherGSProd_base]
  | m + 1, P, B => by
    rw [higherGSUniformProd_eq_snoc, higherGSUniformChain_succ, higherGSProd_step,
      ← higherGSUniformProd_eq_higherGSProd r b m]
    have hsub : (blockDiagMatrix (B 0)).submatrix (Fin.cast rfl) id = blockDiagMatrix (B 0) := rfl
    rw [hsub]

private lemma higherGSUniformPermChain_allPermMatrices (r b : ℕ) :
    (m : ℕ) → {P : Fin (m + 1) → Matrix (Fin (r * b)) (Fin (r * b)) ℝ} →
    (∀ i, (P i).IsPermutationMatrix) → (higherGSUniformPermChain r b m P).AllPermMatrices
  | 0, P, hP => by
    rw [higherGSUniformPermChain_zero, HigherGSPermChain.allPermMatrices_base]
    exact hP 0
  | m + 1, P, hP => by
    rw [higherGSUniformPermChain_succ, HigherGSPermChain.allPermMatrices_step]
    exact ⟨higherGSUniformPermChain_allPermMatrices r b m fun i ↦ hP i.succ, hP 0⟩

/-- Every uniform higher-order $\mathcal{GS}$ matrix lies in the general `InHigherGSClass`. -/
theorem higherGSUniformProd_mem_inHigherGSClass (m r b : ℕ)
    {P : Fin (m + 1) → Matrix (Fin (r * b)) (Fin (r * b)) ℝ}
    (hP : ∀ i, (P i).IsPermutationMatrix)
    (B : Fin m → Fin r → Matrix (Fin b) (Fin b) ℝ) :
    InHigherGSClass (higherGSUniformPermChain r b m P) (higherGSUniformProd r b m P B) :=
  ⟨higherGSUniformPermChain_allPermMatrices r b m hP, higherGSUniformChain r b m P B,
    higherGSUniformChain_toPermChain r b m P B, higherGSUniformProd_eq_higherGSProd r b m P B⟩

/-- In the uniform higher-order $\mathcal{GS}$ product, if every block `B t j` is orthogonal and
every `P i` is a permutation matrix, then `higherGSUniformProd r b m P B` is orthogonal. -/
theorem higherGSUniformProd_mem_orthogonalGroup (r b : ℕ) :
    (m : ℕ) → {P : Fin (m + 1) → Matrix (Fin (r * b)) (Fin (r * b)) ℝ} →
    (∀ i, (P i).IsPermutationMatrix) →
    {B : Fin m → Fin r → Matrix (Fin b) (Fin b) ℝ} →
    (∀ t j, B t j ∈ Matrix.orthogonalGroup (Fin b) ℝ) →
    higherGSUniformProd r b m P B ∈ Matrix.orthogonalGroup (Fin (r * b)) ℝ
  | 0, P, hP, _, _ => by
    rcases (isPermutationMatrix_iff_exists_permMat (P 0)).mp (hP 0) with ⟨σ, hσ⟩
    rw [higherGSUniformProd_zero, hσ]
    exact permMat_mem_orthogonalGroup σ
  | m + 1, P, hP, B, hB => by
    have ih := higherGSUniformProd_mem_orthogonalGroup r b m (fun i ↦ hP i.castSucc)
      fun t j ↦ hB t.castSucc j
    have hPtop : P (Fin.last (m + 1)) ∈ Matrix.orthogonalGroup (Fin (r * b)) ℝ := by
      rcases (isPermutationMatrix_iff_exists_permMat _).mp (hP (Fin.last (m + 1))) with ⟨σ, hσ⟩
      rw [hσ]
      exact permMat_mem_orthogonalGroup σ
    have hblk : blockDiagMatrix (B (Fin.last m)) ∈ Matrix.orthogonalGroup (Fin (r * b)) ℝ :=
      blockDiagMatrix_mem_orthogonalGroup fun j ↦ hB (Fin.last m) j
    rw [higherGSUniformProd_succ]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hPtop hblk) ih

/-- Product of `m` permuted block-diagonal factors
`∏_{i=m-1}^0 (L i * blockDiagMatrix (B i) * R i)` as in Block Butterfly, BOFT, and order-`p`
Monarch parameterizations (`arxiv.tex:150-152, 363-365`). -/
def permutedBlockProd (r b : ℕ) :
    (m : ℕ) → (Fin m → Matrix (Fin (r * b)) (Fin (r * b)) ℝ) →
    (Fin m → Fin r → Matrix (Fin b) (Fin b) ℝ) →
    (Fin m → Matrix (Fin (r * b)) (Fin (r * b)) ℝ) →
    Matrix (Fin (r * b)) (Fin (r * b)) ℝ
  | 0, _, _, _ => 1
  | m + 1, L, B, R =>
      (L (Fin.last m) * blockDiagMatrix (B (Fin.last m)) * R (Fin.last m)) *
        permutedBlockProd r b m (fun i ↦ L i.castSucc) (fun i ↦ B i.castSucc)
          (fun i ↦ R i.castSucc)

/-- Collapses adjacent right/left factor permutations `(L, R)` into a single `m + 1` permutation
tuple for `higherGSUniformProd`. -/
def collapsePerms (r b : ℕ) : (m : ℕ) →
    (Fin m → Matrix (Fin (r * b)) (Fin (r * b)) ℝ) →
    (Fin m → Matrix (Fin (r * b)) (Fin (r * b)) ℝ) →
    Fin (m + 1) → Matrix (Fin (r * b)) (Fin (r * b)) ℝ
  | 0, _, _ => fun _ ↦ 1
  | m + 1, L, R => fun i ↦
      if h0 : i.1 = 0 then R 0
      else if hm1 : i.1 = m + 1 then L ⟨m, Nat.lt_succ_self m⟩
      else
        have hi : i.1 < m + 2 := i.2
        R ⟨i.1, by omega⟩ * L ⟨i.1 - 1, by omega⟩

private lemma isPermutationMatrix_mul {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsPermutationMatrix) (hQ : Q.IsPermutationMatrix) :
    (P * Q).IsPermutationMatrix := by
  rcases (isPermutationMatrix_iff_exists_permMat P).mp hP with ⟨σ, rfl⟩
  rcases (isPermutationMatrix_iff_exists_permMat Q).mp hQ with ⟨τ, rfl⟩
  rw [← permMat_mul]
  exact permMat_isPermutationMatrix _

private lemma collapsePerms_isPermutationMatrix (r b : ℕ) :
    (m : ℕ) → {L R : Fin m → Matrix (Fin (r * b)) (Fin (r * b)) ℝ} →
    (∀ i, (L i).IsPermutationMatrix) → (∀ i, (R i).IsPermutationMatrix) →
    ∀ j, (collapsePerms r b m L R j).IsPermutationMatrix
  | 0, _, _, _, _, _ => by
    rw [collapsePerms, ← permMat_one]; exact permMat_isPermutationMatrix 1
  | m + 1, L, R, hL, hR, j => by
    dsimp only [collapsePerms]
    split_ifs
    · exact hR 0
    · exact hL ⟨m, Nat.lt_succ_self m⟩
    · exact isPermutationMatrix_mul (hR _) (hL _)

private lemma higherGSUniformProd_mul_top (r b : ℕ) :
    (m : ℕ) → (X : Matrix (Fin (r * b)) (Fin (r * b)) ℝ) →
    (P : Fin (m + 1) → Matrix (Fin (r * b)) (Fin (r * b)) ℝ) →
    (B : Fin m → Fin r → Matrix (Fin b) (Fin b) ℝ) →
    higherGSUniformProd r b m (fun i ↦ if i = Fin.last m then X * P i else P i) B =
      X * higherGSUniformProd r b m P B
  | 0, X, P, B => by
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [higherGSUniformProd_zero, higherGSUniformProd_zero, h0,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  | m + 1, X, P, B => by
    rw [higherGSUniformProd_succ, higherGSUniformProd_succ]
    have hcast :
        (fun i : Fin (m + 1) ↦
          if i.castSucc = Fin.last (m + 1) then X * P i.castSucc else P i.castSucc) =
          fun i : Fin (m + 1) ↦ P i.castSucc := by
      funext i
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.castSucc_lt_last i).ne]
    have htop : (if Fin.last (m + 1) = Fin.last (m + 1) then X * P (Fin.last (m + 1))
        else P (Fin.last (m + 1))) = X * P (Fin.last (m + 1)) :=
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [htop, hcast]
    simp only [Matrix.mul_assoc]

/-- Every product of `m` permuted block-diagonal factors coincides with
`higherGSUniformProd r b m (collapsePerms r b m L R) B`. -/
theorem permutedBlockProd_eq_higherGSUniformProd (r b : ℕ) :
    (m : ℕ) → (L : Fin m → Matrix (Fin (r * b)) (Fin (r * b)) ℝ) →
    (B : Fin m → Fin r → Matrix (Fin b) (Fin b) ℝ) →
    (R : Fin m → Matrix (Fin (r * b)) (Fin (r * b)) ℝ) →
    permutedBlockProd r b m L B R =
      higherGSUniformProd r b m (collapsePerms r b m L R) B
  | 0, _, _, _ => rfl
  | 1, L, B, R => by
    rw [permutedBlockProd, permutedBlockProd, Matrix.mul_one, higherGSUniformProd_succ,
      higherGSUniformProd_zero]
    have h1 : collapsePerms r b 1 L R (Fin.last 1) = L 0 := by simp [collapsePerms]
    have h0 : collapsePerms r b 1 L R (0 : Fin 1).castSucc = R 0 := by simp [collapsePerms]
    have hlast : Fin.last 0 = (0 : Fin 1) := rfl
    rw [h1, h0, hlast]
  | m + 2, L, B, R => by
    have ih := permutedBlockProd_eq_higherGSUniformProd r b (m + 1)
      (fun i ↦ L i.castSucc) (fun i ↦ B i.castSucc) (fun i ↦ R i.castSucc)
    have htop : collapsePerms r b (m + 2) L R (Fin.last (m + 2)) = L (Fin.last (m + 1)) := by
      dsimp only [collapsePerms]
      rw [dite_eq_right (by simp), dite_eq_left (by simp)]
      rfl
    have hcast :
        (fun i : Fin (m + 2) ↦ collapsePerms r b (m + 2) L R i.castSucc) =
          fun i : Fin (m + 2) ↦
            if i = Fin.last (m + 1) then
              R (Fin.last (m + 1)) *
                collapsePerms r b (m + 1) (fun j ↦ L j.castSucc) (fun j ↦ R j.castSucc) i
            else collapsePerms r b (m + 1) (fun j ↦ L j.castSucc) (fun j ↦ R j.castSucc) i := by
      funext i
      dsimp only [collapsePerms]
      by_cases hi : i = Fin.last (m + 1)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
        have h0c : i.castSucc.1 ≠ 0 := by simp [hi]
        have hm2 : i.castSucc.1 ≠ m + 1 + 1 := by simp [hi]
        have h0 : i.1 ≠ 0 := by simp [hi]
        have hm1 : i.1 = m + 1 := by simp [hi]
        rw [dite_eq_right h0c, dite_eq_right hm2, dite_eq_right h0, dite_eq_left hm1]
        congr 1
        · exact congrArg R (Fin.ext (by simp [hi]))
        · exact congrArg L (Fin.ext (by simp [hi]))
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
        have hi_lt : i.1 < m + 1 := by
          have := i.2
          have : i.1 ≠ m + 1 := fun h ↦ hi (Fin.ext h)
          omega
        by_cases hi0 : i.1 = 0
        · have h0c : i.castSucc.1 = 0 := by simp [hi0]
          rw [dite_eq_left h0c, dite_eq_left hi0]
          rfl
        · have h0c : i.castSucc.1 ≠ 0 := by simp [hi0]
          have hm2 : i.castSucc.1 ≠ m + 1 + 1 := by simp; omega
          have hm1 : i.1 ≠ m + 1 := hi_lt.ne
          rw [dite_eq_right h0c, dite_eq_right hm2, dite_eq_right hi0, dite_eq_right hm1]
          rfl
    conv_rhs => rw [higherGSUniformProd_succ, htop, hcast, higherGSUniformProd_mul_top]
    rw [permutedBlockProd, ih]
    simp only [Matrix.mul_assoc]

private lemma higherGSUniformProd_eq_permutedBlockProd (r b : ℕ) :
    (m : ℕ) → (P : Fin (m + 2) → Matrix (Fin (r * b)) (Fin (r * b)) ℝ) →
    (B : Fin (m + 1) → Fin r → Matrix (Fin b) (Fin b) ℝ) →
    higherGSUniformProd r b (m + 1) P B =
      permutedBlockProd r b (m + 1) (fun i ↦ P i.succ) B (fun i ↦ if i = 0 then P 0 else 1)
  | 0, P, B => by
    rw [higherGSUniformProd_succ, higherGSUniformProd_zero, permutedBlockProd, permutedBlockProd,
      Matrix.mul_one]
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    have h0c : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
    have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
    have hite : (if (0 : Fin 1) = 0 then P 0 else 1) = P 0 :=
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [← h0, h0c, h1, hite]
  | m + 1, P, B => by
    have ih := higherGSUniformProd_eq_permutedBlockProd r b m
      (fun i ↦ P i.castSucc) (fun i ↦ B i.castSucc)
    have h0c : (0 : Fin (m + 2)).castSucc = 0 := rfl
    simp only [h0c] at ih
    rw [higherGSUniformProd_succ, permutedBlockProd]
    have hne : Fin.last (m + 1) ≠ (0 : Fin (m + 2)) := Fin.last_pos.ne'
    have hR : (if Fin.last (m + 1) = (0 : Fin (m + 2)) then P 0 else 1) = 1 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hne
    have hcastR : (fun i : Fin (m + 1) ↦
        if i.castSucc = (0 : Fin (m + 2)) then P 0 else 1) =
        fun i : Fin (m + 1) ↦ if i = 0 then P 0 else 1 := by
      funext i
      by_cases hi : i = 0
      · subst hi; simp
      · have hci : i.castSucc ≠ 0 := fun h ↦ hi (Fin.ext (by simpa using congrArg Fin.val h))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hci,
          ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    have htop : (Fin.last (m + 1)).succ = Fin.last (m + 2) := rfl
    have hcastL : (fun i : Fin (m + 1) ↦ P i.castSucc.succ) =
        fun i : Fin (m + 1) ↦ P i.succ.castSucc := rfl
    rw [hR, Matrix.mul_one, htop, hcastR, hcastL, ← ih]

/-- Characterization of `InHigherGSUniformClass` via products of permuted block-diagonal factors
(Remark 2, `arxiv.tex:363-365`, and BOFT factors, `arxiv.tex:150-152`). -/
theorem inHigherGSUniformClass_iff_permutedBlockProd (m r b : ℕ)
    (A : Matrix (Fin (r * b)) (Fin (r * b)) ℝ) :
    (∃ P, InHigherGSUniformClass (m + 1) r b P A) ↔
      ∃ L B R, (∀ i, (L i).IsPermutationMatrix) ∧ (∀ i, (R i).IsPermutationMatrix) ∧
        A = permutedBlockProd r b (m + 1) L B R := by
  constructor
  · rintro ⟨P, hP, B, rfl⟩
    refine ⟨fun i ↦ P i.succ, B, fun i ↦ if i = 0 then P 0 else 1, fun i ↦ hP i.succ, ?_,
      higherGSUniformProd_eq_permutedBlockProd r b m P B⟩
    intro i
    dsimp only
    split_ifs
    · exact hP 0
    · rw [← permMat_one]; exact permMat_isPermutationMatrix 1
  · rintro ⟨L, B, R, hL, hR, rfl⟩
    exact ⟨collapsePerms r b (m + 1) L R, collapsePerms_isPermutationMatrix r b (m + 1) hL hR, B,
      permutedBlockProd_eq_higherGSUniformProd r b (m + 1) L B R⟩

/-- If every factor in `permutedBlockProd` has permutation outer matrices and orthogonal blocks,
then the product is orthogonal (BOFT / Remark 1–2). -/
theorem permutedBlockProd_mem_orthogonalGroup (r b m : ℕ)
    {L R : Fin m → Matrix (Fin (r * b)) (Fin (r * b)) ℝ}
    (hL : ∀ i, (L i).IsPermutationMatrix) (hR : ∀ i, (R i).IsPermutationMatrix)
    {B : Fin m → Fin r → Matrix (Fin b) (Fin b) ℝ}
    (hB : ∀ t j, B t j ∈ Matrix.orthogonalGroup (Fin b) ℝ) :
    permutedBlockProd r b m L B R ∈ Matrix.orthogonalGroup (Fin (r * b)) ℝ := by
  rw [permutedBlockProd_eq_higherGSUniformProd]
  exact higherGSUniformProd_mem_orthogonalGroup r b m
    (collapsePerms_isPermutationMatrix r b m hL hR) hB

end HigherOrderGS

/-! ### Appendix C: Comparison with Monarch Matrices -/

section MonarchComparison

/-- Generalized Monarch matrix class: matrices of the form
`P₁ * blockDiagMatrix L * P₂ * blockDiagMatrix R` subject to the Monarch dimension coupling
`kL = bR₁` and `kR = bL₂`, where `P₁` is a permutation matrix and `P₂ = P_{(kL, kL * kR)}`. -/
def IsMonarchMatrix (kL kR bL₁ bL₂ bR₁ bR₂ : ℕ) (hL : kL = bR₁) (hR : kR = bL₂)
    (P₁ : Matrix (Fin (kL * bL₁)) (Fin (kL * bL₁)) ℝ)
    (P₂ : Matrix (Fin (kL * bL₂)) (Fin (kL * bL₂)) ℝ)
    (A : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ) : Prop :=
  P₁.IsPermutationMatrix ∧
  (∃ hkL : 0 < kL,
    P₂ = (transposePermMatrix kL (kL * kR) hkL ⟨kR, rfl⟩).reindex
      (finCongr (by rw [hR])) (finCongr (by rw [hR]))) ∧
  ∃ (L : Fin kL → Matrix (Fin bL₁) (Fin bL₂) ℝ)
    (R : Fin kR → Matrix (Fin bR₁) (Fin bR₂) ℝ),
    A = P₁ * (blockDiagMatrix L * P₂ *
      (blockDiagMatrix R).submatrix (Fin.cast (by rw [← hL, ← hR, mul_comm])) id)

/-- Definitional unfolding of `IsMonarchMatrix`. -/
theorem isMonarchMatrix_def (kL kR bL₁ bL₂ bR₁ bR₂ : ℕ) (hL : kL = bR₁) (hR : kR = bL₂)
    (P₁ : Matrix (Fin (kL * bL₁)) (Fin (kL * bL₁)) ℝ)
    (P₂ : Matrix (Fin (kL * bL₂)) (Fin (kL * bL₂)) ℝ)
    (A : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ) :
    IsMonarchMatrix kL kR bL₁ bL₂ bR₁ bR₂ hL hR P₁ P₂ A ↔
      P₁.IsPermutationMatrix ∧
      (∃ hkL : 0 < kL,
        P₂ = (transposePermMatrix kL (kL * kR) hkL ⟨kR, rfl⟩).reindex
          (finCongr (by rw [hR])) (finCongr (by rw [hR]))) ∧
      ∃ (L : Fin kL → Matrix (Fin bL₁) (Fin bL₂) ℝ)
        (R : Fin kR → Matrix (Fin bR₁) (Fin bR₂) ℝ),
        A = P₁ * (blockDiagMatrix L * P₂ *
          (blockDiagMatrix R).submatrix (Fin.cast (by rw [← hL, ← hR, mul_comm])) id) := by rfl

/-- Monarch matrices are a special case of $\mathcal{GS}(P_1, P_2, I)$. -/
theorem isMonarchMatrix_mem_inGSClass {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ} (hL : kL = bR₁) (hR : kR = bL₂)
    {P₁ : Matrix (Fin (kL * bL₁)) (Fin (kL * bL₁)) ℝ}
    {P₂ : Matrix (Fin (kL * bL₂)) (Fin (kL * bL₂)) ℝ}
    {A : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ}
    (hA : IsMonarchMatrix kL kR bL₁ bL₂ bR₁ bR₂ hL hR P₁ P₂ A) :
    InGSClass kL kR bL₁ bL₂ bR₁ bR₂ (by rw [← hL, ← hR, mul_comm]) P₁ P₂ 1 A := by
  rcases (isMonarchMatrix_def _ _ _ _ _ _ hL hR P₁ P₂ A).mp hA with
    ⟨hP₁, ⟨hkL, rfl⟩, L, R, hmul⟩
  rw [inGSClass_def]
  refine ⟨hP₁, ?_, ?_, L, R, ?_⟩
  · have htr := transposePermMatrix_isPermutationMatrix kL (kL * kR) hkL ⟨kR, rfl⟩
    rcases (isPermutationMatrix_iff_exists_permMat _).mp htr with ⟨σ, hσ⟩
    rw [isPermutationMatrix_iff_exists_permMat]
    refine ⟨(finCongr (by rw [hR])).symm.trans (σ.trans (finCongr (by rw [hR]))), ?_⟩
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hσ, permMat_apply, permMat_apply]
    simp only [Equiv.trans_apply, Equiv.symm_apply_eq]
    rfl
  · rw [← permMat_one]
    exact permMat_isPermutationMatrix 1
  · rw [hmul, Matrix.mul_one]

/-- Coincidence with Monarch matrices: for the Monarch dimension coupling `kL = bR₁`, `kR = bL₂`
and permutations `P₁`, `P₂ = P_{(kL, kL * kR)}`, `InGSClass ... P₁ P₂ 1 A` coincides with
`IsMonarchMatrix`. -/
theorem isMonarchMatrix_iff_inGSClass {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ}
    (hkL : 0 < kL) (hL : kL = bR₁) (hR : kR = bL₂)
    {P₁ : Matrix (Fin (kL * bL₁)) (Fin (kL * bL₁)) ℝ} (hP₁ : P₁.IsPermutationMatrix)
    (A : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ) :
    let P₂ := (transposePermMatrix kL (kL * kR) hkL ⟨kR, rfl⟩).reindex
      (finCongr (by rw [hR])) (finCongr (by rw [hR]))
    IsMonarchMatrix kL kR bL₁ bL₂ bR₁ bR₂ hL hR P₁ P₂ A ↔
      InGSClass kL kR bL₁ bL₂ bR₁ bR₂ (by rw [← hL, ← hR, mul_comm]) P₁ P₂ 1 A := by
  intro P₂
  constructor
  · exact isMonarchMatrix_mem_inGSClass hL hR
  · intro hGS
    rcases (inGSClass_def _ _ _ _ _ _ _ _ _ _ _).mp hGS with ⟨_, _, _, L, R, hA⟩
    exact ⟨hP₁, ⟨hkL, rfl⟩, L, R, by simpa [Matrix.mul_one] using hA⟩

/-- Every `bL₁ × bR₂` block of `P₁ᵀ * A` for a Monarch matrix `A` has rank at most `1`. -/
theorem monarch_block_rank_le_one {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ} (hL : kL = bR₁) (hR : kR = bL₂)
    {P₁ : Matrix (Fin (kL * bL₁)) (Fin (kL * bL₁)) ℝ}
    {P₂ : Matrix (Fin (kL * bL₂)) (Fin (kL * bL₂)) ℝ}
    {A : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ}
    (hA : IsMonarchMatrix kL kR bL₁ bL₂ bR₁ bR₂ hL hR P₁ P₂ A)
    (k₁ : Fin kL) (k₂ : Fin kR) :
    (extractBlock (P₁ᵀ * A) k₁ k₂).rank ≤ 1 := by
  subst hL
  subst hR
  rcases (isMonarchMatrix_def _ _ _ _ _ _ rfl rfl P₁ P₂ A).mp hA with
    ⟨hP₁, ⟨hkL, rfl⟩, L, R, hmul⟩
  rcases (isPermutationMatrix_iff_exists_permMat P₁).mp hP₁ with ⟨σ₁, rfl⟩
  have hP₁T : (permMat σ₁)ᵀ * permMat σ₁ = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp (permMat_mem_orthogonalGroup σ₁)
  have hre : (transposePermMatrix kL (kL * kR) hkL ⟨kR, rfl⟩).reindex
      (finCongr rfl) (finCongr rfl) = transposePermMatrix kL (kL * kR) hkL ⟨kR, rfl⟩ := by
    ext i j
    simp [Matrix.reindex_apply]
  have hP₁A : (permMat σ₁)ᵀ * A =
      blockDiagMatrix L * transposePermMatrix kL (kL * kR) hkL ⟨kR, rfl⟩ *
        (blockDiagMatrix R).submatrix (Fin.cast (mul_comm kL kR)) id := by
    rw [hmul, hre, ← Matrix.mul_assoc, hP₁T, Matrix.one_mul]
  let σ := transposePerm kL (kL * kR) hkL ⟨kR, rfl⟩
  have hσ_map : ∀ a : Fin kL, ∀ b : Fin kR,
      σ (Fin.cast (mul_comm kR kL) (blockProdEquiv kR kL (a, b))) =
        blockProdEquiv kL kR (b, a) := by
    intro a b
    apply Fin.ext
    rw [transposePerm_apply_val, Fin.val_cast, blockProdEquiv_apply_val, blockProdEquiv_apply_val,
      Nat.mul_div_right kR hkL]
    have hmod : (b.1 * kL + a.1) % kL = a.1 := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt a.2]
    have hdiv : (b.1 * kL + a.1) / kL = b.1 := by
      rw [mul_comm b.1 kL, Nat.mul_add_div hkL, Nat.div_eq_of_lt a.2, add_zero]
    rw [hmod, hdiv]
  have hblock : extractBlock ((permMat σ₁)ᵀ * A) k₁ k₂ =
      Matrix.vecMulVec (fun r ↦ L k₁ r k₂) (fun c ↦ R k₂ k₁ c) := by
    ext r c
    rw [extractBlock_apply, hP₁A, Matrix.mul_assoc, transposePermMatrix_def, permMat_mul_eq,
      Matrix.mul_apply, Matrix.vecMulVec_apply]
    have hinv_sum := Fintype.sum_equiv σ
      (fun u : Fin (kL * kR) ↦
        blockDiagMatrix L (blockProdEquiv kL bL₁ (r, k₁)) (σ u) *
          (Matrix.of fun i j ↦
            (blockDiagMatrix R).submatrix (Fin.cast (mul_comm kL kR)) id (σ⁻¹ i) j) (σ u)
            (blockProdEquiv kR bR₂ (c, k₂)))
      (fun t : Fin (kL * kR) ↦
        blockDiagMatrix L (blockProdEquiv kL bL₁ (r, k₁)) t *
          (Matrix.of fun i j ↦
            (blockDiagMatrix R).submatrix (Fin.cast (mul_comm kL kR)) id (σ⁻¹ i) j) t
            (blockProdEquiv kR bR₂ (c, k₂)))
      (fun _ ↦ rfl)
    rw [← hinv_sum]
    simp only [Matrix.of_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
      Matrix.submatrix_apply, id_eq]
    have hreidx := Fintype.sum_equiv
      ((blockProdEquiv kR kL).trans (finCongr (mul_comm kR kL)))
      (fun p : Fin kL × Fin kR ↦
        blockDiagMatrix L (blockProdEquiv kL bL₁ (r, k₁))
            (σ (Fin.cast (mul_comm kR kL) (blockProdEquiv kR kL p))) *
          blockDiagMatrix R (blockProdEquiv kR kL p) (blockProdEquiv kR bR₂ (c, k₂)))
      (fun u : Fin (kL * kR) ↦
        blockDiagMatrix L (blockProdEquiv kL bL₁ (r, k₁)) (σ u) *
          blockDiagMatrix R (Fin.cast (mul_comm kL kR) u) (blockProdEquiv kR bR₂ (c, k₂)))
      (fun p ↦ by simp only [Equiv.trans_apply, finCongr_apply]; congr 2)
    rw [← hreidx, Fintype.sum_prod_type, Finset.sum_eq_single k₁]
    · rw [Finset.sum_eq_single k₂]
      · rw [hσ_map k₁ k₂, blockDiagMatrix_apply_eq, blockDiagMatrix_apply_eq]
      · intro k₂' _ hk₂'
        rw [blockDiagMatrix_apply_ne R k₂' k₂ k₁ c hk₂', mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k₁' _ hk₁'
      refine Finset.sum_eq_zero fun k₂' _ ↦ ?_
      by_cases hk₂' : k₂' = k₂
      · rw [hk₂', hσ_map k₁' k₂, blockDiagMatrix_apply_ne L k₁ k₁' r k₂ hk₁'.symm, zero_mul]
      · rw [blockDiagMatrix_apply_ne R k₂' k₂ k₁' c hk₂', mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hblock]
  exact Matrix.rank_vecMulVec_le _ _

/-- Square-block Monarch dimension constraint: when `bL₁ = bL₂ = bL`, `bR₁ = bR₂ = bR`,
`m = n` (`kL * bL = kR * bR`), and `kL = bR`, `kR = bL`, the total number of blocks satisfies
`kL * kR = n`. -/
theorem monarch_square_block_constraint {n kL kR bL bR : ℕ}
    (hm : kL * bL = n) (_hn : kR * bR = n) (_hL : kL = bR) (hR : kR = bL) :
    kL * kR = n := by
  rw [hR, hm]

private lemma one_mem_inGSClass (kL kR bL bR : ℕ) (hs : kL * bL = kR * bR) :
    InGSClass kL kR bL bL bR bR hs 1 1 1
      ((1 : Matrix (Fin (kL * bL)) (Fin (kL * bL)) ℝ).submatrix id (Fin.cast hs.symm)) := by
  rw [inGSClass_def]
  refine ⟨permMat_one ▸ permMat_isPermutationMatrix 1,
    permMat_one ▸ permMat_isPermutationMatrix 1,
    permMat_one ▸ permMat_isPermutationMatrix 1, fun _ ↦ 1, fun _ ↦ 1, ?_⟩
  rw [blockDiagMatrix_one, blockDiagMatrix_one]
  ext i j
  simp [Matrix.submatrix_apply, Matrix.one_apply, Fin.ext_iff]

/-- Strict separation of $\mathcal{GS}$ from Monarch and order-$p$ Monarch matrices. -/
theorem gsClass_separates_monarch :
    (InGSClass 2 2 2 2 2 2 rfl 1 1 1 (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
      1 < (extractBlock (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) 0 0).rank ∧
      ∀ P₂, ¬ IsMonarchMatrix 2 2 2 2 2 2 rfl rfl 1 P₂ (1 : Matrix (Fin 4) (Fin 4) ℝ)) ∧
    (InGSClass 2 2 8 8 8 8 rfl 1 1 1 (1 : Matrix (Fin 16) (Fin 16) ℝ) ∧
      (2 * 2 ≠ 16 ∧ (2 : ℕ) ≠ 8)) ∧
    (InGSClass 3 4 4 4 3 3 rfl 1 1 1 (1 : Matrix (Fin 12) (Fin 12) ℝ) ∧
      ∀ a p : ℕ, 2 ≤ p → a ^ p ≠ 12) := by
  have h1_4 :
      (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix id (Fin.cast (rfl : 2 * 2 = 2 * 2).symm) = 1 :=
    rfl
  have h1_16 :
      (1 : Matrix (Fin 16) (Fin 16) ℝ).submatrix id (Fin.cast (rfl : 2 * 8 = 2 * 8).symm) = 1 :=
    rfl
  have h1_12 :
      (1 : Matrix (Fin 12) (Fin 12) ℝ).submatrix id (Fin.cast (rfl : 3 * 4 = 4 * 3).symm) = 1 :=
    rfl
  refine ⟨⟨h1_4 ▸ one_mem_inGSClass 2 2 2 2 rfl, ?_, ?_⟩,
    ⟨h1_16 ▸ one_mem_inGSClass 2 2 8 8 rfl, by decide, by decide⟩,
    ⟨h1_12 ▸ one_mem_inGSClass 3 4 4 3 rfl, ?_⟩⟩
  · rw [extractBlock_one_eq (0 : Fin 2), Matrix.rank_one, Fintype.card_fin]
    decide
  · intro P₂ hmon
    have hle := monarch_block_rank_le_one rfl rfl hmon 0 0
    rw [Matrix.transpose_one, Matrix.one_mul, extractBlock_one_eq (0 : Fin 2), Matrix.rank_one,
      Fintype.card_fin] at hle
    omega
  · intro a p hp hap
    have ha_gt1 : 1 < a := by
      by_contra ha
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : a ≤ 1) with rfl | rfl
      · rw [zero_pow (by omega)] at hap; omega
      · rw [one_pow] at hap; omega
    have ha_lt4 : a < 4 := by
      by_contra ha4
      have h16 : 4 ^ 2 ≤ a ^ p :=
        le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) hp)
      omega
    rcases (by omega : a = 2 ∨ a = 3) with rfl | rfl
    · have hp_le3 : p ≤ 3 := by
        by_contra hp4
        have h16 : 2 ^ 4 ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      interval_cases p <;> norm_num at hap
    · have hp_le2 : p ≤ 2 := by
        by_contra hp3
        have h27 : 3 ^ 3 ≤ 3 ^ p := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      interval_cases p
      norm_num at hap

/-- Every order-`p` Monarch factorization (`p ≥ 1`, size `a ^ p × a ^ p` with `p` permuted
block-diagonal factors of `a ^ (p - 1)` blocks of size `a × a`, `arxiv.tex:363-365, 715`)
belongs to `InHigherGSUniformClass p (a ^ (p - 1)) a`. -/
theorem orderPMonarch_mem_inHigherGSUniformClass {a p : ℕ} (hp : 1 ≤ p)
    {L R : Fin p → Matrix (Fin (a ^ (p - 1) * a)) (Fin (a ^ (p - 1) * a)) ℝ}
    (hL : ∀ i, (L i).IsPermutationMatrix) (hR : ∀ i, (R i).IsPermutationMatrix)
    (B : Fin p → Fin (a ^ (p - 1)) → Matrix (Fin a) (Fin a) ℝ) :
    a ^ (p - 1) * a = a ^ p ∧
      ∃ P, InHigherGSUniformClass p (a ^ (p - 1)) a P
        (permutedBlockProd (a ^ (p - 1)) a p L B R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  refine ⟨by rw [Nat.succ_sub_one, pow_succ], collapsePerms (a ^ m) a (m + 1) L R,
    collapsePerms_isPermutationMatrix (a ^ m) a (m + 1) hL hR, B,
    permutedBlockProd_eq_higherGSUniformProd (a ^ m) a (m + 1) L B R⟩

end MonarchComparison

/-! ### Section 5.2 & Appendix D: Density Threshold (`th:m`), Erratum, and BOFT Comparison -/

section DensityBounds

/-- A matrix is dense if every entry is nonzero. -/
def IsDenseMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, A i j ≠ 0

/-- Definitional unfolding of `IsDenseMatrix`. -/
theorem isDenseMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsDenseMatrix A ↔ ∀ i j, A i j ≠ 0 := by rfl

/-- Characterization of `IsDenseMatrix`. -/
theorem isDenseMatrix_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsDenseMatrix A ↔ ∀ i j, A i j ≠ 0 := by rfl

private lemma transposePerm_div_block_rb {r b : ℕ} (hr : 0 < r) (hb : 0 < b)
    (z : Fin (r * b)) :
    (transposePerm r (r * b) hr ⟨b, rfl⟩ z).1 / b = z.1 % r := by
  rw [transposePerm_apply_val, Nat.mul_div_right b hr]
  have hdiv : z.1 / r < b := Nat.div_lt_of_lt_mul z.2
  rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hdiv, add_zero]

private def allOnesBlocks (r b : ℕ) : Fin r → Matrix (Fin b) (Fin b) ℝ :=
  fun _ ↦ Matrix.of fun _ _ ↦ 1

private lemma blockDiag_allOnes_apply {r b : ℕ} (x y : Fin (r * b)) :
    blockDiagMatrix (allOnesBlocks r b) x y = if x.1 / b = y.1 / b then 1 else 0 := by
  rw [blockDiagMatrix_apply]
  have hblk : ((blockProdEquiv r b).symm x).2 = ((blockProdEquiv r b).symm y).2 ↔
      x.1 / b = y.1 / b := by
    rw [Fin.ext_iff, blockProdEquiv_symm_snd_val, blockProdEquiv_symm_snd_val]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (hblk.mp h₁) h₂
  · exact absurd (hblk.mpr h₂) h₁
  · rfl

private lemma blockDiag_allOnes_nonneg {r b : ℕ} (x y : Fin (r * b)) :
    0 ≤ blockDiagMatrix (allOnesBlocks r b) x y := by
  rw [blockDiag_allOnes_apply]
  split_ifs <;> norm_num

private lemma mul_permMat_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    0 ≤ (M * permMat σ) i j := by
  rw [mul_permMat_eq, Matrix.of_apply]
  exact hM i (σ j)

private noncomputable def densityCore (r b : ℕ) (hr : 0 < r) :
    ℕ → Matrix (Fin (r * b)) (Fin (r * b)) ℝ
  | 0 => blockDiagMatrix (allOnesBlocks r b)
  | t + 1 =>
      (blockDiagMatrix (allOnesBlocks r b) * transposePermMatrix r (r * b) hr ⟨b, rfl⟩) *
        densityCore r b hr t

private lemma densityCore_nonneg (r b : ℕ) (hr : 0 < r) :
    ∀ t (i j : Fin (r * b)), 0 ≤ densityCore r b hr t i j
  | 0, i, j => blockDiag_allOnes_nonneg i j
  | t + 1, i, j => by
    rw [densityCore, Matrix.mul_apply]
    refine Finset.sum_nonneg fun z _ ↦ mul_nonneg ?_ (densityCore_nonneg r b hr t z j)
    rw [transposePermMatrix_def]
    exact mul_permMat_nonneg blockDiag_allOnes_nonneg _ i z

private lemma densityCore_ge_one (r b : ℕ) (hr : 0 < r) (hb : 0 < b) :
    ∀ (t : ℕ) (x j : Fin (r * b)) (u : ℕ), u < b ^ t →
      x.1 / b ≡ (j.1 / b) * b ^ t + u [MOD r] →
      1 ≤ densityCore r b hr t x j
  | 0, x, j, u, hu, hmod => by
    rw [pow_zero, Nat.lt_one_iff] at hu
    subst hu
    rw [pow_zero, mul_one, add_zero] at hmod
    have hx_lt : x.1 / b < r := Nat.div_lt_of_lt_mul (mul_comm r b ▸ x.2)
    have hj_lt : j.1 / b < r := Nat.div_lt_of_lt_mul (mul_comm r b ▸ j.2)
    have heq : x.1 / b = j.1 / b := by
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hj_lt] at hmod
    rw [densityCore, blockDiag_allOnes_apply, ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
  | t + 1, x, j, u', hu', hmod => by
    let u := u' / b
    let w := u' % b
    have hu : u < b ^ t := by
      rw [pow_succ, mul_comm] at hu'
      exact Nat.div_lt_of_lt_mul hu'
    have hw : w < b := Nat.mod_lt _ hb
    let q := ((j.1 / b) * b ^ t + u) % r
    have hq : q < r := Nat.mod_lt _ hr
    let z : Fin (r * b) := ⟨q * b + w, by nlinarith⟩
    have hz_div : z.1 / b = q := by
      simp only [z]
      rw [mul_comm q b, Nat.mul_add_div hb, Nat.div_eq_of_lt hw, add_zero]
    have hz_mod : z.1 % r = x.1 / b := by
      have hx_lt : x.1 / b < r := Nat.div_lt_of_lt_mul (mul_comm r b ▸ x.2)
      have hu'_eq : u' = b * u + w := (Nat.div_add_mod u' b).symm
      have hstep1 : z.1 ≡ ((j.1 / b) * b ^ t + u) * b + w [MOD r] :=
        ((Nat.mod_modEq _ r).mul_right b).add_right w
      have hstep2 : ((j.1 / b) * b ^ t + u) * b + w = (j.1 / b) * b ^ (t + 1) + u' := by
        rw [hu'_eq, pow_succ]; ring
      have h12 : z.1 ≡ x.1 / b [MOD r] :=
        (hstep1.trans (hstep2 ▸ Nat.ModEq.rfl)).trans hmod.symm
      change z.1 % r = (x.1 / b) % r at h12
      rwa [Nat.mod_eq_of_lt hx_lt] at h12
    have hcore_z : 1 ≤ densityCore r b hr t z j := by
      refine densityCore_ge_one r b hr hb t z j u hu ?_
      rw [hz_div, Nat.ModEq, Nat.mod_mod]
    have hjp_z :
        (blockDiagMatrix (allOnesBlocks r b) * transposePermMatrix r (r * b) hr ⟨b, rfl⟩) x z =
          1 := by
      rw [transposePermMatrix_def, mul_permMat_eq, Matrix.of_apply, blockDiag_allOnes_apply,
        transposePerm_div_block_rb hr hb, hz_mod]
      exact ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
    rw [densityCore, Matrix.mul_apply]
    have hle_sum :
        (blockDiagMatrix (allOnesBlocks r b) * transposePermMatrix r (r * b) hr ⟨b, rfl⟩) x z *
            densityCore r b hr t z j ≤
          ∑ z' : Fin (r * b),
            (blockDiagMatrix (allOnesBlocks r b) * transposePermMatrix r (r * b) hr ⟨b, rfl⟩)
              x z' * densityCore r b hr t z' j := by
      refine Finset.single_le_sum (fun z' _ ↦ mul_nonneg ?_ (densityCore_nonneg r b hr t z' j))
        (Finset.mem_univ z)
      rw [transposePermMatrix_def]
      exact mul_permMat_nonneg blockDiag_allOnes_nonneg _ x z'
    have h1_mul : (1 : ℝ) ≤
        (blockDiagMatrix (allOnesBlocks r b) * transposePermMatrix r (r * b) hr ⟨b, rfl⟩) x z *
          densityCore r b hr t z j := by
      rw [hjp_z, one_mul]; exact hcore_z
    exact le_trans h1_mul hle_sum

private lemma uniformAllOnes_eq_densityCore (r b : ℕ) (hr : 0 < r)
    (σL σR : Equiv.Perm (Fin (r * b))) :
    ∀ k : ℕ,
      higherGSUniformProd r b (k + 1)
        (fun i ↦ if i = 0 then permMat σR
          else if i = Fin.last (k + 1) then permMat σL
          else transposePermMatrix r (r * b) hr ⟨b, rfl⟩)
        (fun _ ↦ allOnesBlocks r b) =
        permMat σL * densityCore r b hr k * permMat σR
  | 0 => by
    rw [higherGSUniformProd_succ, higherGSUniformProd_zero]
    have h00 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
    simp [h00, densityCore, Matrix.mul_assoc]
  | k + 1 => by
    let P : Fin (k + 3) → Matrix (Fin (r * b)) (Fin (r * b)) ℝ := fun i ↦
      if i = 0 then permMat σR
      else if i = Fin.last (k + 2) then permMat σL
      else transposePermMatrix r (r * b) hr ⟨b, rfl⟩
    let σ := transposePerm r (r * b) hr ⟨b, rfl⟩
    have ih := uniformAllOnes_eq_densityCore r b hr σ σR k
    have hPcast : (fun i : Fin (k + 2) ↦ P i.castSucc) = fun i : Fin (k + 2) ↦
        if i = 0 then permMat σR
        else if i = Fin.last (k + 1) then permMat σ
        else transposePermMatrix r (r * b) hr ⟨b, rfl⟩ := by
      funext i
      dsimp only [P]
      by_cases hi0 : i = 0
      · subst hi0
        have hc0 : (0 : Fin (k + 2)).castSucc = 0 := rfl
        simp [hc0]
      · have hci0 : i.castSucc ≠ 0 := fun h ↦ hi0 (Fin.ext (by simpa using congrArg Fin.val h))
        have hcil : i.castSucc ≠ Fin.last (k + 2) := (Fin.castSucc_lt_last i).ne
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hci0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hcil),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hi0)]
        split_ifs
        · rw [transposePermMatrix_def]
        · rfl
    change P (Fin.last (k + 2)) * blockDiagMatrix (allOnesBlocks r b) *
        higherGSUniformProd r b (k + 1) (fun i ↦ P i.castSucc) (fun _ ↦ allOnesBlocks r b) = _
    rw [hPcast, ih]
    have hlast : P (Fin.last (k + 2)) = permMat σL := by
      have hl0 : Fin.last (k + 2) ≠ (0 : Fin (k + 3)) := Fin.last_pos.ne'
      simp [P, hl0]
    rw [hlast, densityCore, ← transposePermMatrix_def]
    simp only [Matrix.mul_assoc]

/-- Density sufficiency: for `b ≥ 2`, `r ≥ 1`, and any permutations `σL, σR`, taking
`m = 1 + ⌈log_b r⌉` layers with middle permutations `P_{(r, br)}` yields a dense matrix in
`InHigherGSUniformClass` (with every entry at least `1`). -/
theorem th_m_sufficiency {b r : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r)
    (σL σR : Equiv.Perm (Fin (r * b))) :
    let k := Nat.ceil (Real.logb b r)
    let m := k + 1
    let P : Fin (m + 1) → Matrix (Fin (r * b)) (Fin (r * b)) ℝ := fun i ↦
      if i = 0 then permMat σR
      else if i = Fin.last m then permMat σL
      else transposePermMatrix r (r * b) hr ⟨b, rfl⟩
    ∃ A : Matrix (Fin (r * b)) (Fin (r * b)) ℝ,
      InHigherGSUniformClass m r b P A ∧ IsDenseMatrix A ∧ ∀ i j, 1 ≤ A i j := by
  intro k m P
  let B : Fin m → Fin r → Matrix (Fin b) (Fin b) ℝ := fun _ ↦ allOnesBlocks r b
  refine ⟨higherGSUniformProd r b m P B, ⟨?_, B, rfl⟩, ?_⟩
  · intro i
    dsimp only [P]
    split_ifs
    · exact permMat_isPermutationMatrix σR
    · exact permMat_isPermutationMatrix σL
    · exact transposePermMatrix_isPermutationMatrix r (r * b) hr ⟨b, rfl⟩
  · have hb_real : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
    have hr_real : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hpow_le : (r : ℝ) ≤ (b : ℝ) ^ k := by
      have h1 : (r : ℝ) = (b : ℝ) ^ Real.logb b r :=
        (Real.rpow_logb (by linarith) hb_real.ne' hr_real).symm
      rw [h1, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hb_real.le (Nat.le_ceil _)
    have hpow_nat : r ≤ b ^ k := by exact_mod_cast hpow_le
    have hge1 : ∀ i j : Fin (r * b), 1 ≤ higherGSUniformProd r b m P B i j := by
      intro i j
      have hprod : higherGSUniformProd r b m P B =
          permMat σL * densityCore r b hr k * permMat σR :=
        uniformAllOnes_eq_densityCore r b hr σL σR k
      rw [hprod, permMat_mul_eq, mul_permMat_eq]
      simp only [Matrix.of_apply]
      let x := σL⁻¹ i
      let y := σR j
      let target := ((y.1 / b) * b ^ k) % r
      let u := (r + x.1 / b - target) % r
      have htarget : target < r := Nat.mod_lt _ hr
      have hu_lt : u < b ^ k := lt_of_lt_of_le (Nat.mod_lt _ hr) hpow_nat
      have hmod : x.1 / b ≡ (y.1 / b) * b ^ k + u [MOD r] := by
        have hu_sum : target + (r + x.1 / b - target) = r + x.1 / b :=
          Nat.add_sub_of_le (le_trans htarget.le (Nat.le_add_right r _))
        change (x.1 / b) % r = ((y.1 / b) * b ^ k + u) % r
        calc (x.1 / b) % r = (r + x.1 / b) % r := (Nat.add_mod_left r _).symm
          _ = (target + (r + x.1 / b - target)) % r := by rw [hu_sum]
          _ = ((y.1 / b * b ^ k) % r + u % r) % r := by simp [target, u]
          _ = (y.1 / b * b ^ k + u) % r := (Nat.add_mod _ _ _).symm
      exact densityCore_ge_one r b hr (by omega) k x y u hu_lt hmod
    exact ⟨fun i j ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one (hge1 i j)), hge1⟩

/-- Density sufficiency stated directly for arbitrary permutation matrices `P_L` and `P_R`
(`th:m`, `arxiv.tex:403-406`). -/
theorem th_m_sufficiency_permMatrix {b r : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r)
    {P_L P_R : Matrix (Fin (r * b)) (Fin (r * b)) ℝ}
    (hPL : P_L.IsPermutationMatrix) (hPR : P_R.IsPermutationMatrix) :
    let k := Nat.ceil (Real.logb b r)
    let m := k + 1
    let P : Fin (m + 1) → Matrix (Fin (r * b)) (Fin (r * b)) ℝ := fun i ↦
      if i = 0 then P_R
      else if i = Fin.last m then P_L
      else transposePermMatrix r (r * b) hr ⟨b, rfl⟩
    ∃ A : Matrix (Fin (r * b)) (Fin (r * b)) ℝ,
      InHigherGSUniformClass m r b P A ∧ IsDenseMatrix A ∧ ∀ i j, 1 ≤ A i j := by
  rcases (isPermutationMatrix_iff_exists_permMat P_L).mp hPL with ⟨σL, rfl⟩
  rcases (isPermutationMatrix_iff_exists_permMat P_R).mp hPR with ⟨σR, rfl⟩
  exact th_m_sufficiency hb hr σL σR

private noncomputable def colSupport {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    Finset (Fin m) :=
  Finset.univ.filter fun i ↦ A i j ≠ 0

private lemma colSupport_permMat_mul_card {m n : ℕ} (σ : Equiv.Perm (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    (colSupport (permMat σ * A) j).card = (colSupport A j).card := by
  refine Finset.card_bij (fun i _ ↦ σ⁻¹ i) ?_ ?_ ?_
  · intro i hi
    simp only [colSupport, Finset.mem_filter, Finset.mem_univ, true_and, permMat_mul_eq,
      Matrix.of_apply] at hi ⊢
    exact hi
  · intro _ _ _ _ h
    exact σ⁻¹.injective h
  · intro k hk
    refine ⟨σ k, ?_, Equiv.symm_apply_apply σ k⟩
    simp only [colSupport, Finset.mem_filter, Finset.mem_univ, true_and, permMat_mul_eq,
      Matrix.of_apply] at hk ⊢
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    exact hk

private lemma colSupport_blockDiagMatrix_mul_card {r b n : ℕ} (hb : 0 < b)
    (B : Fin r → Matrix (Fin b) (Fin b) ℝ) (A : Matrix (Fin (r * b)) (Fin n) ℝ) (j : Fin n) :
    (colSupport (blockDiagMatrix B * A) j).card ≤ b * (colSupport A j).card := by
  have hsub : colSupport (blockDiagMatrix B * A) j ⊆
      (colSupport A j).biUnion fun k ↦
        Finset.univ.filter fun i : Fin (r * b) ↦ i.1 / b = k.1 / b := by
    intro i hi
    simp only [colSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Matrix.mul_apply] at hi
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    rw [Finset.mem_biUnion]
    refine ⟨k, by simp [colSupport, right_ne_zero_of_mul hk], ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    by_contra hdiv
    apply left_ne_zero_of_mul hk
    rw [blockDiagMatrix_apply]
    refine ite_eq_right_iff.mpr fun heq ↦ False.elim (hdiv ?_)
    simpa [blockProdEquiv_symm_snd_val] using congrArg Fin.val heq
  have hfiber : ∀ k : Fin (r * b),
      (Finset.univ.filter fun i : Fin (r * b) ↦ i.1 / b = k.1 / b).card ≤ b := by
    intro k
    calc (Finset.univ.filter fun i : Fin (r * b) ↦ i.1 / b = k.1 / b).card
        ≤ (Finset.univ : Finset (Fin b)).card := by
          refine Finset.card_le_card_of_injOn (fun i ↦ ⟨i.1 % b, Nat.mod_lt _ hb⟩)
            (fun _ _ ↦ Finset.mem_univ _) ?_
          intro i₁ hi₁ i₂ hi₂ hmod
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          apply Fin.ext
          have hmod_val : i₁.1 % b = i₂.1 % b := congrArg Fin.val hmod
          calc i₁.1 = b * (i₁.1 / b) + i₁.1 % b := (Nat.div_add_mod i₁.1 b).symm
            _ = b * (i₂.1 / b) + i₂.1 % b := by rw [hi₁, hi₂, hmod_val]
            _ = i₂.1 := Nat.div_add_mod i₂.1 b
      _ = b := Fintype.card_fin b
  calc (colSupport (blockDiagMatrix B * A) j).card
      ≤ ((colSupport A j).biUnion fun k ↦
          Finset.univ.filter fun i : Fin (r * b) ↦ i.1 / b = k.1 / b).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ k ∈ colSupport A j,
          (Finset.univ.filter fun i : Fin (r * b) ↦ i.1 / b = k.1 / b).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ colSupport A j, b := Finset.sum_le_sum fun k _ ↦ hfiber k
    _ = b * (colSupport A j).card := by rw [Finset.sum_const_nat (fun _ _ ↦ rfl), mul_comm]

private lemma colSupport_higherGSUniformProd_card (r b : ℕ) (hb : 0 < b) :
    (m : ℕ) → {P : Fin (m + 1) → Matrix (Fin (r * b)) (Fin (r * b)) ℝ} →
    (∀ i, (P i).IsPermutationMatrix) →
    (B : Fin m → Fin r → Matrix (Fin b) (Fin b) ℝ) →
    ∀ j : Fin (r * b), (colSupport (higherGSUniformProd r b m P B) j).card ≤ b ^ m
  | 0, P, hP, _, j => by
    rcases (isPermutationMatrix_iff_exists_permMat (P 0)).mp (hP 0) with ⟨σ, hσ⟩
    rw [higherGSUniformProd_zero, hσ, pow_zero]
    have hcard : colSupport (permMat σ) j ⊆ ({σ j} : Finset (Fin (r * b))) := by
      intro i hi
      simp only [colSupport, Finset.mem_filter, Finset.mem_univ, true_and, permMat_apply] at hi
      rw [Finset.mem_singleton]
      by_contra hne
      exact hi (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
    exact le_trans (Finset.card_le_card hcard) (by simp)
  | m + 1, P, hP, B, j => by
    rcases (isPermutationMatrix_iff_exists_permMat (P (Fin.last (m + 1)))).mp
      (hP (Fin.last (m + 1))) with ⟨σ, hσ⟩
    have ih := colSupport_higherGSUniformProd_card r b hb m
      (fun i ↦ hP i.castSucc) (fun i ↦ B i.castSucc) j
    rw [higherGSUniformProd_succ, hσ, Matrix.mul_assoc, colSupport_permMat_mul_card]
    calc (colSupport (blockDiagMatrix (B (Fin.last m)) *
            higherGSUniformProd r b m (fun i ↦ P i.castSucc) (fun i ↦ B i.castSucc)) j).card
        ≤ b * (colSupport (higherGSUniformProd r b m (fun i ↦ P i.castSucc)
            (fun i ↦ B i.castSucc)) j).card :=
          colSupport_blockDiagMatrix_mul_card hb _ _ j
      _ ≤ b * b ^ m := Nat.mul_le_mul_left b ih
      _ = b ^ (m + 1) := (pow_succ' b m).symm

/-- Repaired column-support lower bound: for `b ≥ 2`, `r ≥ 1`, and any `m < 1 + ⌈log_b r⌉`,
every matrix `A` in `InHigherGSUniformClass` has at most `b ^ m` nonzero entries in each column;
since `b ^ m < b * r`, every column contains a zero entry and `A` is not dense. -/
theorem th_m_lower_bound {b r m : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r)
    (hm : m < 1 + Nat.ceil (Real.logb b r))
    {P : Fin (m + 1) → Matrix (Fin (r * b)) (Fin (r * b)) ℝ}
    {A : Matrix (Fin (r * b)) (Fin (r * b)) ℝ}
    (hA : InHigherGSUniformClass m r b P A) :
    (∀ j : Fin (r * b), (Finset.univ.filter fun i : Fin (r * b) ↦ A i j ≠ 0).card ≤ b ^ m) ∧
      b ^ m < b * r ∧
      (∀ j : Fin (r * b), ∃ i : Fin (r * b), A i j = 0) ∧
      ¬ IsDenseMatrix A := by
  rcases hA with ⟨hP, B, rfl⟩
  have hcol : ∀ j : Fin (r * b),
      (Finset.univ.filter fun i : Fin (r * b) ↦ higherGSUniformProd r b m P B i j ≠ 0).card ≤
        b ^ m :=
    fun j ↦ colSupport_higherGSUniformProd_card r b (by omega) m hP B j
  have hlt : b ^ m < b * r := by
    cases m with
    | zero => rw [pow_zero]; nlinarith
    | succ m' =>
      have hlog : (m' : ℝ) < Real.logb b r := Nat.lt_ceil.mp (by omega)
      have hb_real : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
      have hr_real : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      have hpow_lt : (b : ℝ) ^ m' < r := by
        rw [← Real.rpow_natCast, ← Real.rpow_logb (by linarith) hb_real.ne' hr_real]
        exact Real.rpow_lt_rpow_of_exponent_lt hb_real hlog
      have hpow_nat : b ^ m' < r := by exact_mod_cast hpow_lt
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_left hpow_nat (by omega)
  have hzero_col : ∀ j : Fin (r * b),
      ∃ i : Fin (r * b), higherGSUniformProd r b m P B i j = 0 := by
    intro j
    have hcard_lt :
        (Finset.univ.filter fun i : Fin (r * b) ↦
            higherGSUniformProd r b m P B i j ≠ 0).card <
          (Finset.univ : Finset (Fin (r * b))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      calc (Finset.univ.filter _).card ≤ b ^ m := hcol j
        _ < b * r := hlt
        _ = r * b := mul_comm b r
    have hne : (Finset.univ \
        Finset.univ.filter fun i : Fin (r * b) ↦
          higherGSUniformProd r b m P B i j ≠ 0).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hge := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hempty)
      omega
    obtain ⟨i, hi⟩ := hne
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact ⟨i, hi⟩
  refine ⟨hcol, hlt, hzero_col, ?_⟩
  intro hdense
  have hrb_pos : 0 < r * b := Nat.mul_pos hr (by omega)
  obtain ⟨i, hi⟩ := hzero_col ⟨0, hrb_pos⟩
  exact hdense i ⟨0, hrb_pos⟩ hi

/-- Counterexample refuting the literal zero-blocks claim: for `b = 2, r = 2, m = 1`
(`1 < 1 + ⌈log_2 2⌉ = 2`), choosing `P₂ = 1`, `P₁ = P_{(2, 4)}`, and `2 × 2` orthogonal rotation
blocks yields an orthogonal matrix in `InHigherGSUniformClass 1 2 2` every `2 × 2` block of
which is nonzero. -/
theorem th_m_zero_blocks_counterexample :
    1 < 1 + Nat.ceil (Real.logb 2 2) ∧
    ∃ (P : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ)
      (A : Matrix (Fin 4) (Fin 4) ℝ),
      InHigherGSUniformClass 1 2 2 P A ∧
      A ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      ∀ k₁ k₂ : Fin 2, extractBlock (k₁ := 2) (k₂ := 2) (b₁ := 2) (b₂ := 2) A k₁ k₂ ≠ 0 := by
  have hm_lt : 1 < 1 + Nat.ceil (Real.logb 2 2) := by
    rw [Real.logb_self_eq_one (by norm_num), Nat.ceil_one]; decide
  let P : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ := fun i ↦
    if i = 0 then transposePermMatrix 2 4 (by decide) ⟨2, rfl⟩ else 1
  let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, 4 / 5; -4 / 5, 3 / 5]
  let B : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ Q₀
  let A := higherGSUniformProd 2 2 1 P B
  have hP_perm : ∀ i : Fin 2, (P i).IsPermutationMatrix := by
    intro i; fin_cases i
    · exact transposePermMatrix_isPermutationMatrix 2 4 (by decide) ⟨2, rfl⟩
    · simp only [P, Fin.isValue, ← permMat_one]; exact permMat_isPermutationMatrix 1
  have hQ₀_ortho : Q₀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hA_ortho : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ :=
    higherGSUniformProd_mem_orthogonalGroup 2 2 1 hP_perm fun _ _ ↦ hQ₀_ortho
  have hA_eq : A =
      blockDiagMatrix (fun _ : Fin 2 ↦ Q₀) *
        transposePermMatrix 2 4 (by decide) ⟨2, rfl⟩ := by
    change higherGSUniformProd 2 2 1 P B = _
    rw [higherGSUniformProd_succ, higherGSUniformProd_zero]
    have hP1 : P (Fin.last 1) = 1 := by simp [P]
    have hP0 : P (0 : Fin 1).castSucc = transposePermMatrix 2 4 (by decide) ⟨2, rfl⟩ := by
      simp [P]
    rw [hP1, Matrix.one_mul, hP0]
  have hperm_val : ∀ j : Fin 4,
      transposePerm 2 4 (by decide) ⟨2, rfl⟩ j = ![0, 2, 1, 3] j := by
    intro j; rw [Fin.ext_iff, transposePerm_apply_val]; fin_cases j <;> decide
  have hb00 : blockProdEquiv 2 2 (0, 0) = 0 := by ext; rw [blockProdEquiv_apply_val]; rfl
  have hb01 : blockProdEquiv 2 2 (0, 1) = 2 := by ext; rw [blockProdEquiv_apply_val]; rfl
  have hb10 : blockProdEquiv 2 2 (1, 0) = 1 := by ext; rw [blockProdEquiv_apply_val]; rfl
  have hb11 : blockProdEquiv 2 2 (1, 1) = 3 := by ext; rw [blockProdEquiv_apply_val]; rfl
  have hblk_nz : ∀ k₁ k₂ : Fin 2,
      extractBlock (k₁ := 2) (k₂ := 2) (b₁ := 2) (b₂ := 2) A k₁ k₂ ≠ 0 := by
    rw [Fin.forall_fin_two]
    simp_rw [Fin.forall_fin_two]
    have step : ∀ k₁ k₂ r c : Fin 2,
        blockDiagMatrix (fun _ : Fin 2 ↦ Q₀) (blockProdEquiv 2 2 (r, k₁))
          (![0, 2, 1, 3] (blockProdEquiv 2 2 (c, k₂))) ≠ 0 →
        extractBlock (k₁ := 2) (k₂ := 2) (b₁ := 2) (b₂ := 2) A k₁ k₂ ≠ 0 := by
      intro k₁ k₂ r c hne hzero
      have hrc := congrFun (congrFun hzero r) c
      rw [extractBlock_apply, hA_eq, transposePermMatrix_def, mul_permMat_eq,
        Matrix.of_apply, Matrix.zero_apply, hperm_val] at hrc
      exact hne hrc
    refine ⟨⟨step 0 0 0 0 ?_, step 0 1 0 0 ?_⟩, ⟨step 1 0 0 1 ?_, step 1 1 0 1 ?_⟩⟩
    · rw [hb00, show (![0, 2, 1, 3] : Fin 4 → Fin 4) 0 = 0 by decide,
        ← hb00, blockDiagMatrix_apply_eq]
      norm_num [Q₀]
    · rw [hb00, hb01, show (![0, 2, 1, 3] : Fin 4 → Fin 4) 2 = 1 by decide,
        ← hb00, ← hb10, blockDiagMatrix_apply_eq]
      norm_num [Q₀]
    · rw [hb01, hb10, show (![0, 2, 1, 3] : Fin 4 → Fin 4) 1 = 2 by decide,
        ← hb01, blockDiagMatrix_apply_eq]
      norm_num [Q₀]
    · rw [hb01, hb11, show (![0, 2, 1, 3] : Fin 4 → Fin 4) 3 = 3 by decide,
        ← hb01, ← hb11, blockDiagMatrix_apply_eq]
      norm_num [Q₀]
  exact ⟨hm_lt, P, A, ⟨hP_perm, B, rfl⟩, hA_ortho, hblk_nz⟩

/-- Numerical comparison at `d = 1024, b = 32, r = 32`: BOFT requires `1 + ⌈log_2 32⌉ = 6`
matrices (`6 * 32^3 = 196608` parameters), whereas $\mathcal{GS}(P_L, P_{(32, 1024)}, P_R)$
requires `1 + ⌈log_{32} 32⌉ = 2` matrices (`2 * 32^3 = 65536` parameters). -/
theorem boft_vs_gs_1024 :
    1 + Nat.ceil (Real.logb 2 32) = 6 ∧
    1 + Nat.ceil (Real.logb 32 32) = 2 ∧
    6 * 32 ^ 3 = 196608 ∧
    2 * 32 ^ 3 = 65536 := by
  have hlog2 : Real.logb 2 32 = 5 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
    norm_num
  have hlog32 : Real.logb 32 32 = 1 := Real.logb_self_eq_one (by norm_num)
  rw [hlog2, hlog32]
  norm_num

end DensityBounds

end Papers.arxiv_2406_10019
