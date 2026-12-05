module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustav Eriksson, "Efficient discretization
   of the Laplacian on complex geometries", arXiv:2404.09050, https://arxiv.org/abs/2404.09050.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.ContinuousSBP.MultiBlock
public import Papers.arxiv_2404_09050.SingleBlock

import Mathlib.Algebra.Order.Star.Real

/-!
# Multi-Block Continuous SBP Laplace Operator (Section 3)

Formalization of Section 3 of Gustav Eriksson, *Efficient discretization of the Laplacian on
complex geometries* (`arXiv:2404.09050`, 2024):

- Stacked physical coordinates `S` (eq. `16`) and deduplication identity `S = E Ŝ` (eq. `19`).
- Remark 1 (`remark1_non_gll_sbp`): applicability of the continuous SBP Green's identity to
  non-GLL 1D SBP operators (instantiated on the 2-node trapezoidal SBP operator on `[0, 1]²`).
- Two-block curvilinear domain `TwoBlockDomain`, block operators `H_Ω⁺`, `D_L⁺`, `D_x⁺`, `D_y⁺`
  (eqs. `20–22`), and boundary partition `(e_{∂Ω_i}, d_{∂Ω_i}, H_{∂Ω_i})` (`i = 1, 2, 3`, eq. `23`).
- Remark 2 (`TwoBlockDomain.interfaceQuadrature_eq`):
  `H_e^{(l)} = H_w^{(r)}`.
- One-sided SAT modified operator `D̃_L⁺` (eq. `24`), exact block-matrix characterization, and
  proof `TwoBlockDomain.oneSidedReducedLaplacian_eq_reducedLaplacian` that the one-sided reduced
  operator equals the symmetric `MultiBlockGrid.reducedLaplacian`.
- Lemma 1 (`TwoBlockDomain.twoBlock_lemma1`, eqs. `25–28`) and the
  general `K`-block discrete Green's first identity
  (`TwoBlockDomain.generalMultiBlock_greensFirstIdentity`, eq. `34`).

## Main declarations

- `Papers.arxiv_2404_09050`: `stackedCoords`, `stackedCoords_eq_embedding_mul`,
  `remark1_non_gll_sbp`, `twoBlockPairEquiv`, `twoBlockSumToSigma`, `twoBlockSumEquiv`,
  `TwoBlockDomain`, `IsTwoBlockConforming`, `TwoBlockDomain.interfaceQuadrature_eq`,
  `TwoBlockDomain.toMultiBlockGrid`, `TwoBlockDomain.toMultiBlockGrid_conforming`, `stackRows`,
  `stackDiag`, `TwoBlockDomain.bdry1Extract`, `TwoBlockDomain.bdry1NormalDeriv`,
  `TwoBlockDomain.bdry1Norm`, `TwoBlockDomain.bdry2Extract`, `TwoBlockDomain.bdry2NormalDeriv`,
  `TwoBlockDomain.bdry2Norm`, `TwoBlockDomain.bdry3Extract`, `TwoBlockDomain.bdry3NormalDeriv`,
  `TwoBlockDomain.bdry3Norm`, `TwoBlockDomain.bdryNorm_posDef`,
  `TwoBlockDomain.oneSidedModifiedLaplacian`, `TwoBlockDomain.oneSidedSAT_eq_fromBlocks`,
  `TwoBlockDomain.oneSidedReducedLaplacian`,
  `TwoBlockDomain.oneSidedReducedLaplacian_eq_reducedLaplacian`, `TwoBlockDomain.twoBlock_lemma1`,
  `TwoBlockDomain.generalMultiBlock_greensFirstIdentity`.

## Source correspondence

- `report.tex` (Section 3, `arXiv:2404.09050v1`):
  eqs. `(16)–(24)`, Remark `1`, Remark `2`,
  Lemma `1` (`\label{lemma: lapl_sbp_prop}`, eqs. `25–28`), eq. `(34)`.

## Formalization Notes

None in Section 3 statements (a proof-display superscript typo `d_k^{(l)}` in eq. `(32)` is
disclosed in `README.md`).
-/

@[expose] public section

namespace Papers.arxiv_2404_09050

open scoped Matrix
open NumericalAnalysis.SummationByParts
open PaperLib.NumericalAnalysis.SummationByParts

/-! ### 1. Global Coordinate Stacking, Embedding `S = E Ŝ`, and Remark 1 (eqs. 16–19) -/

/-- Stacked global coordinate matrix `S ∈ ℝ^{N × 2}` collecting `(x_p, y_p)` across all `K`
blocks (eq. `16`). -/
def stackedCoords {K N : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N)
    (blocks : ∀ b, CurvilinearBlock (m b)) : Matrix (Fin N) (Fin 2) ℝ :=
  Matrix.of fun p c ↦ let x := e.symm p
    if c = 0 then (blocks x.1).x x.2 else (blocks x.1).y x.2

theorem stackedCoords_def {K N : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N)
    (blocks : ∀ b, CurvilinearBlock (m b)) : stackedCoords e blocks = Matrix.of fun p c ↦
      let x := e.symm p; if c = 0 then (blocks x.1).x x.2 else (blocks x.1).y x.2 := rfl

/-- Embedding coordinate identity `S = E Ŝ` (eq. `19`) whenever `φ` merges only nodes with
identical physical coordinates. -/
theorem stackedCoords_eq_embedding_mul {K N Nhat : ℕ} {m : Fin K → ℕ}
    (e : ((b : Fin K) × (Fin (m b) × Fin (m b))) ≃ Fin N)
    (blocks : ∀ b, CurvilinearBlock (m b)) (φ : Fin N → Fin Nhat)
    (Shat : Matrix (Fin Nhat) (Fin 2) ℝ)
    (hcoord : ∀ p c, stackedCoords e blocks p c = Shat (φ p) c) :
    stackedCoords e blocks = embeddingMatrix φ * Shat := by
  ext p c; rw [Matrix.mul_apply, Finset.sum_eq_single (φ p)]
  · simp [embeddingMatrix_apply, hcoord]
  · intro j _ hj; simp [embeddingMatrix_apply, hj.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Remark 1 witness: a non-GLL 1D SBP operator (the 2-node trapezoidal SBP operator on `[0, 1]`)
satisfies `IsPaperFirstDerivSBP` and yields the single-block discrete Green's first identity on
`[0, 1]²`. -/
theorem remark1_non_gll_sbp (u v : Fin 2 × Fin 2 → ℝ) :
    let B : CurvilinearBlock 2 :=
      { D₁ := trapezoidalDiff, ω := trapezoidalWeights
        x := fun ij ↦ trapezoidalGrid ij.1, y := fun ij ↦ trapezoidalGrid ij.2 }
    IsPaperFirstDerivSBP (Matrix.diagonal B.ω) B.D₁ ∧ (∀ ij, 0 < B.jacobian ij) ∧
      sbpInner B.volumeNorm u (physLaplacian B.D₁ B.x B.y *ᵥ v) =
        -sbpInner B.volumeNorm (physDx B.D₁ B.x B.y *ᵥ u) (physDx B.D₁ B.x B.y *ᵥ v) -
          sbpInner B.volumeNorm (physDy B.D₁ B.x B.y *ᵥ u) (physDy B.D₁ B.x B.y *ᵥ v) +
          (sbpInner (faceNormWest B.ω B.D₁ B.x B.y) (faceWest 2 *ᵥ u)
              (normalDerivWest B.D₁ B.x B.y *ᵥ v) +
            sbpInner (faceNormEast B.ω B.D₁ B.x B.y) (faceEast 2 *ᵥ u)
              (normalDerivEast B.D₁ B.x B.y *ᵥ v) +
            sbpInner (faceNormSouth B.ω B.D₁ B.x B.y) (faceSouth 2 *ᵥ u)
              (normalDerivSouth B.D₁ B.x B.y *ᵥ v) +
            sbpInner (faceNormNorth B.ω B.D₁ B.x B.y) (faceNorth 2 *ᵥ u)
              (normalDerivNorth B.D₁ B.x B.y *ᵥ v)) := by
  intro B
  have hsbp1 : IsFirstDerivSBP (Matrix.diagonal trapezoidalWeights) trapezoidalDiff :=
    IsFSBPOperator.isFirstDerivSBP isFSBPOperator_trapezoidal
  have hsbp : IsPaperFirstDerivSBP (Matrix.diagonal B.ω) B.D₁ :=
    (isPaperFirstDerivSBP_iff_isFirstDerivSBP le_rfl _ _).mpr hsbp1
  have h1 : trapezoidalDiff *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = 0 := by
    ext i; fin_cases i <;> simp [trapezoidalDiff_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hid : trapezoidalDiff *ᵥ trapezoidalGrid = fun _ ↦ (1 : ℝ) := by
    ext i; fin_cases i <;>
      simp [trapezoidalDiff_def, trapezoidalGrid_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hJ : ∀ ij : Fin 2 × Fin 2, 0 < B.jacobian ij := fun ij ↦ by
    have hxξ : metricXξ B.D₁ B.x ij = 1 := by
      rw [metricXξ_apply, tensorDξ_mulVec]; exact congr_fun hid ij.1
    have hxη : metricXη B.D₁ B.x ij = 0 := by
      rw [metricXη_apply, tensorDη_mulVec]
      have hz := congr_fun h1 ij.2; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hz
      calc ∑ l : Fin 2, B.D₁ ij.2 l * B.x (ij.1, l)
          = trapezoidalGrid ij.1 * ∑ l : Fin 2, trapezoidalDiff ij.2 l := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
              change B.D₁ ij.2 l * trapezoidalGrid ij.1 = _; ring
        _ = 0 := by
              rw [show (∑ l : Fin 2, trapezoidalDiff ij.2 l) = 0 by simpa using hz, mul_zero]
    have hyξ : metricYξ B.D₁ B.y ij = 0 := by
      rw [metricYξ_apply, tensorDξ_mulVec]
      have hz := congr_fun h1 ij.1; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hz
      calc ∑ k : Fin 2, B.D₁ ij.1 k * B.y (k, ij.2)
          = trapezoidalGrid ij.2 * ∑ k : Fin 2, trapezoidalDiff ij.1 k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
              change B.D₁ ij.1 k * trapezoidalGrid ij.2 = _; ring
        _ = 0 := by
              rw [show (∑ k : Fin 2, trapezoidalDiff ij.1 k) = 0 by simpa using hz, mul_zero]
    have hyη : metricYη B.D₁ B.y ij = 1 := by
      rw [metricYη_apply, tensorDη_mulVec]; exact congr_fun hid ij.2
    rw [CurvilinearBlock.jacobian_apply, metricJacobian_apply, hxξ, hxη, hyξ, hyη]; norm_num
  exact ⟨hsbp, hJ, singleBlock_greensFirstIdentity B le_rfl hsbp hJ u v⟩

/-! ### 2. Two-Block Curvilinear Domain and Boundary Partition (Section 3, eqs. 20–28) -/

/-- Canonical node equivalence flattening `Fin 2 × (Fin m × Fin m)` into `Fin (m * m + m * m)`. -/
def twoBlockPairEquiv (m : ℕ) : ((_ : Fin 2) × (Fin m × Fin m)) ≃ Fin (m * m + m * m) :=
  (multiBlockNodeEquiv (fun _ : Fin 2 ↦ m)).trans (finCongr (by rw [Fin.sum_univ_two]))

theorem twoBlockPairEquiv_def (m : ℕ) : twoBlockPairEquiv m =
    (multiBlockNodeEquiv (fun _ : Fin 2 ↦ m)).trans (finCongr (by rw [Fin.sum_univ_two])) := rfl

/-- Canonical equivalence flattening `(Fin m × Fin m) ⊕ (Fin m × Fin m)` into
`(b : Fin 2) × (Fin m × Fin m)`. -/
def twoBlockSumToSigma (m : ℕ) :
    (Fin m × Fin m) ⊕ (Fin m × Fin m) ≃ ((_ : Fin 2) × (Fin m × Fin m)) where
  toFun | .inl ij => ⟨0, ij⟩ | .inr ij => ⟨1, ij⟩
  invFun x := match x.1 with | 0 => .inl x.2 | 1 => .inr x.2
  left_inv s := by cases s <;> rfl
  right_inv x := by rcases x with ⟨b, ij⟩; fin_cases b <;> rfl

/-- Sum-type equivalence `(Fin m × Fin m) ⊕ (Fin m × Fin m) ≃ Fin (m * m + m * m)`. -/
def twoBlockSumEquiv (m : ℕ) : (Fin m × Fin m) ⊕ (Fin m × Fin m) ≃ Fin (m * m + m * m) :=
  (twoBlockSumToSigma m).trans (twoBlockPairEquiv m)

theorem twoBlockSumEquiv_def (m : ℕ) : twoBlockSumEquiv m =
    (twoBlockSumToSigma m).trans (twoBlockPairEquiv m) := rfl

private lemma twoBlockPairEquiv_inl (m : ℕ) (ij : Fin m × Fin m) :
    twoBlockPairEquiv m ⟨0, ij⟩ = twoBlockSumEquiv m (Sum.inl ij) := rfl

private lemma twoBlockPairEquiv_inr (m : ℕ) (ij : Fin m × Fin m) :
    twoBlockPairEquiv m ⟨1, ij⟩ = twoBlockSumEquiv m (Sum.inr ij) := rfl

/-- Two-block curvilinear domain `Ω = Ω^{(l)} ∪ Ω^{(r)}` sharing a conforming east–west
interface with deduplication map `φ : Fin (m * m + m * m) → Fin Nhat`. -/
structure TwoBlockDomain (m Nhat : ℕ) where
  /-- Left block `Ω^{(l)}`. -/
  left : CurvilinearBlock m
  /-- Right block `Ω^{(r)}`. -/
  right : CurvilinearBlock m
  /-- Deduplication map collapsing shared interface nodes into `Fin Nhat`. -/
  φ : Fin (m * m + m * m) → Fin Nhat

/-- Conformity conditions for a two-block domain (`2 ≤ m`, shared 1D SBP operator `(ω, D₁)`,
positive weights and Jacobians, surjective `φ`, and matching coordinates and global indices
along the east–west interface). -/
def IsTwoBlockConforming {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) : Prop :=
  2 ≤ m ∧ D.right.D₁ = D.left.D₁ ∧ D.right.ω = D.left.ω ∧
    IsPaperFirstDerivSBP (Matrix.diagonal D.left.ω) D.left.D₁ ∧
    (∀ i, 0 < D.left.ω i) ∧ (∀ ij, 0 < D.left.jacobian ij) ∧
    (∀ ij, 0 < D.right.jacobian ij) ∧ Function.Surjective D.φ ∧
    faceEast m *ᵥ D.left.x = faceWest m *ᵥ D.right.x ∧
    faceEast m *ᵥ D.left.y = faceWest m *ᵥ D.right.y ∧
    ∀ (hm : 0 < m) (j : Fin m), D.φ (twoBlockPairEquiv m ⟨0, (⟨m - 1, Nat.sub_lt hm one_pos⟩, j)⟩) =
      D.φ (twoBlockPairEquiv m ⟨1, (⟨0, hm⟩, j)⟩)

theorem isTwoBlockConforming_def {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    IsTwoBlockConforming D = (2 ≤ m ∧ D.right.D₁ = D.left.D₁ ∧ D.right.ω = D.left.ω ∧
      IsPaperFirstDerivSBP (Matrix.diagonal D.left.ω) D.left.D₁ ∧
      (∀ i, 0 < D.left.ω i) ∧ (∀ ij, 0 < D.left.jacobian ij) ∧
      (∀ ij, 0 < D.right.jacobian ij) ∧ Function.Surjective D.φ ∧
      faceEast m *ᵥ D.left.x = faceWest m *ᵥ D.right.x ∧
      faceEast m *ᵥ D.left.y = faceWest m *ᵥ D.right.y ∧
      ∀ (hm : 0 < m) (j : Fin m),
        D.φ (twoBlockPairEquiv m ⟨0, (⟨m - 1, Nat.sub_lt hm one_pos⟩, j)⟩) =
          D.φ (twoBlockPairEquiv m ⟨1, (⟨0, hm⟩, j)⟩)) := rfl

namespace TwoBlockDomain

/-- Remark 2: when left and right blocks share the same
1D SBP operator and matching interface coordinates, `H_e^{(l)} = H_w^{(r)}`. -/
theorem interfaceQuadrature_eq {m Nhat : ℕ} {D : TwoBlockDomain m Nhat}
    (hD : IsTwoBlockConforming D) :
    faceNormEast D.left.ω D.left.D₁ D.left.x D.left.y =
      faceNormWest D.right.ω D.right.D₁ D.right.x D.right.y := by
  rw [hD.2.1, hD.2.2.1]
  exact faceNormEast_eq_faceNormWest D.left.ω D.left.D₁ hD.2.2.2.2.2.2.2.2.1
    hD.2.2.2.2.2.2.2.2.2.1

/-- Canonical `MultiBlockGrid 2 (m * m + m * m) Nhat 1` associated with a `TwoBlockDomain`. -/
def toMultiBlockGrid {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    MultiBlockGrid 2 (m * m + m * m) Nhat 1 where
  m := fun _ ↦ m
  blocks | 0 => D.left | 1 => D.right
  nodeEquiv := twoBlockPairEquiv m
  φ := D.φ
  pairs := fun _ ↦ { left := (0, .east), right := (1, .west), align := Equiv.refl (Fin m) }

theorem toMultiBlockGrid_def {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    D.toMultiBlockGrid = {
      m := fun _ ↦ m, blocks := fun b ↦ match b with | 0 => D.left | 1 => D.right
      nodeEquiv := twoBlockPairEquiv m, φ := D.φ
      pairs := fun _ ↦ { left := (0, .east), right := (1, .west), align := Equiv.refl (Fin m) } } :=
  rfl

@[simp] theorem toMultiBlockGrid_m {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) (b : Fin 2) :
    D.toMultiBlockGrid.m b = m := rfl

private lemma faceEast_mul_blockRestr_two {m : ℕ} (hm : 0 < m) (j : Fin m)
    (k : Fin (m * m + m * m)) :
    (faceEast m * blockRestr (twoBlockPairEquiv m) 0) j k =
      if twoBlockPairEquiv m ⟨0, (⟨m - 1, Nat.sub_lt hm one_pos⟩, j)⟩ = k then 1 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single ⟨m - 1, Nat.sub_lt hm one_pos⟩]
  · rw [Finset.sum_eq_single j]
    · simp [blockRestr_apply]
    · intro l _ hl; simp [hl.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro a _ ha; exact Finset.sum_eq_zero fun l _ ↦ by simp [Fin.val_ne_of_ne ha]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma faceWest_mul_blockRestr_two {m : ℕ} (hm : 0 < m) (j : Fin m)
    (k : Fin (m * m + m * m)) :
    (faceWest m * blockRestr (twoBlockPairEquiv m) 1) j k =
      if twoBlockPairEquiv m ⟨1, (⟨0, hm⟩, j)⟩ = k then 1 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, hm⟩]
  · rw [Finset.sum_eq_single j]
    · simp [blockRestr_apply]
    · intro l _ hl; simp [hl.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro a _ ha; exact Finset.sum_eq_zero fun l _ ↦ by simp [Fin.val_ne_of_ne ha]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- A conforming `TwoBlockDomain` induces a conforming `MultiBlockGrid`. -/
theorem toMultiBlockGrid_conforming {m Nhat : ℕ} {D : TwoBlockDomain m Nhat}
    (hD : IsTwoBlockConforming D) : IsConformingMultiBlock D.toMultiBlockGrid := by
  have hm0 : 0 < m := by have := hD.1; omega
  refine ⟨fun _ ↦ hD.1, ?_, ?_, ?_, hD.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · intro b; fin_cases b
    · exact (isPaperFirstDerivSBP_iff_isFirstDerivSBP hD.1 _ _).mp hD.2.2.2.1
    · change IsFirstDerivSBP (Matrix.diagonal D.right.ω) D.right.D₁
      rw [hD.2.1, hD.2.2.1]
      exact (isPaperFirstDerivSBP_iff_isFirstDerivSBP hD.1 _ _).mp hD.2.2.2.1
  · intro b i; fin_cases b
    · exact hD.2.2.2.2.1 i
    · change 0 < D.right.ω i; rw [hD.2.2.1]; exact hD.2.2.2.2.1 i
  · intro b ij; fin_cases b
    · exact hD.2.2.2.2.2.1 ij
    · exact hD.2.2.2.2.2.2.1 ij
  · intro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h
    fin_cases r₁; fin_cases r₂; cases b₁ <;> cases b₂ <;>
      simp_all [interfaceFace_apply, toMultiBlockGrid_def]
  · intro r; fin_cases r
    change (faceEast m * blockRestr (twoBlockPairEquiv m) 0) * embeddingMatrix D.φ =
      permMatrix (Equiv.refl (Fin m)) *
        ((faceWest m * blockRestr (twoBlockPairEquiv m) 1) * embeddingMatrix D.φ)
    rw [show permMatrix (Equiv.refl (Fin m)) = 1 by ext i k; rfl, Matrix.one_mul]
    ext j q; rw [Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [faceEast_mul_blockRestr_two hm0, faceWest_mul_blockRestr_two hm0]
    rw [Finset.sum_eq_single (twoBlockPairEquiv m ⟨0, (⟨m - 1, Nat.sub_lt hm0 one_pos⟩, j)⟩),
      Finset.sum_eq_single (twoBlockPairEquiv m ⟨1, (⟨0, hm0⟩, j)⟩)]
    · simp only [↓reduceIte, one_mul, embeddingMatrix_apply]
      rw [hD.2.2.2.2.2.2.2.2.2.2 hm0 j]
    · intro k _ hk; simp [eq_comm, hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro k _ hk; simp [eq_comm, hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro r; fin_cases r
    change faceNormEast D.left.ω D.left.D₁ D.left.x D.left.y =
      permMatrix (Equiv.refl (Fin m)) *
        faceNormWest D.right.ω D.right.D₁ D.right.x D.right.y *
        (permMatrix (Equiv.refl (Fin m)))ᵀ
    rw [show permMatrix (Equiv.refl (Fin m)) = 1 by ext i k; rfl, Matrix.one_mul,
      Matrix.transpose_one, Matrix.mul_one]
    exact interfaceQuadrature_eq hD

/-- Helper stacking two `m`-row matrices `A : Fin m × Fin Nhat` and `B : Fin m × Fin Nhat` into
`Fin (m + m) × Fin Nhat`. -/
def stackRows {m Nhat : ℕ} (A B : Matrix (Fin m) (Fin Nhat) ℝ) :
    Matrix (Fin (m + m)) (Fin Nhat) ℝ :=
  Matrix.of fun k j ↦ Sum.elim (fun i ↦ A i j) (fun i ↦ B i j) (finSumFinEquiv.symm k)

theorem stackRows_def {m Nhat : ℕ} (A B : Matrix (Fin m) (Fin Nhat) ℝ) :
    stackRows A B = Matrix.of fun k j ↦
      Sum.elim (fun i ↦ A i j) (fun i ↦ B i j) (finSumFinEquiv.symm k) := rfl

/-- Helper placing two `m × m` matrices `H₁, H₂` into a `2m × 2m` block-diagonal matrix. -/
def stackDiag {m : ℕ} (H₁ H₂ : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + m)) (Fin (m + m)) ℝ :=
  Matrix.of fun k l ↦ match finSumFinEquiv.symm k, finSumFinEquiv.symm l with
    | .inl i, .inl j => H₁ i j
    | .inr i, .inr j => H₂ i j
    | _, _ => 0

theorem stackDiag_def {m : ℕ} (H₁ H₂ : Matrix (Fin m) (Fin m) ℝ) :
    stackDiag H₁ H₂ = Matrix.of fun k l ↦
      match finSumFinEquiv.symm k, finSumFinEquiv.symm l with
      | .inl i, .inl j => H₁ i j | .inr i, .inr j => H₂ i j | _, _ => 0 := rfl

private lemma stackRows_mulVec {m Nhat : ℕ} (A B : Matrix (Fin m) (Fin Nhat) ℝ) (w : Fin Nhat → ℝ)
    (k : Fin (m + m)) :
    (stackRows A B *ᵥ w) k = Sum.elim (A *ᵥ w) (B *ᵥ w) (finSumFinEquiv.symm k) := by
  simp only [stackRows_def, Matrix.mulVec, dotProduct, Matrix.of_apply]
  cases finSumFinEquiv.symm k <;> rfl

private lemma finSumFinEquiv_symm_castAdd_local {m : ℕ} (x : Fin m) :
    finSumFinEquiv.symm (Fin.castAdd m x) = Sum.inl x :=
  (finSumFinEquiv.symm_apply_eq).mpr rfl

private lemma finSumFinEquiv_symm_natAdd_local {m : ℕ} (x : Fin m) :
    finSumFinEquiv.symm (Fin.natAdd m x) = Sum.inr x :=
  (finSumFinEquiv.symm_apply_eq).mpr rfl

private lemma stackDiag_mulVec {m : ℕ} (H₁ H₂ : Matrix (Fin m) (Fin m) ℝ)
    (u v : Fin m → ℝ) (k : Fin (m + m)) :
    (stackDiag H₁ H₂ *ᵥ (Sum.elim u v ∘ finSumFinEquiv.symm)) k =
      Sum.elim (H₁ *ᵥ u) (H₂ *ᵥ v) (finSumFinEquiv.symm k) := by
  simp only [stackDiag_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply]
  rw [Fin.sum_univ_add]
  simp only [finSumFinEquiv_symm_castAdd_local, finSumFinEquiv_symm_natAdd_local, Sum.elim_inl,
    Sum.elim_inr]
  cases hk : finSumFinEquiv.symm k with
  | inl i => simp only [zero_mul, Finset.sum_const_zero, add_zero]; rfl
  | inr i => simp only [zero_mul, Finset.sum_const_zero, zero_add]; rfl

private lemma stackRows_dotProduct_stackDiag {m Nhat : ℕ}
    (A₁ A₂ B₁ B₂ : Matrix (Fin m) (Fin Nhat) ℝ) (H₁ H₂ : Matrix (Fin m) (Fin m) ℝ)
    (u v : Fin Nhat → ℝ) :
    (stackRows A₁ A₂ *ᵥ u) ⬝ᵥ (stackDiag H₁ H₂ *ᵥ (stackRows B₁ B₂ *ᵥ v)) =
      (A₁ *ᵥ u) ⬝ᵥ (H₁ *ᵥ (B₁ *ᵥ v)) + (A₂ *ᵥ u) ⬝ᵥ (H₂ *ᵥ (B₂ *ᵥ v)) := by
  have hB : stackRows B₁ B₂ *ᵥ v = Sum.elim (B₁ *ᵥ v) (B₂ *ᵥ v) ∘ finSumFinEquiv.symm := by
    ext k; exact stackRows_mulVec B₁ B₂ v k
  rw [hB, dotProduct]
  simp_rw [stackRows_mulVec, stackDiag_mulVec]
  rw [Fin.sum_univ_add]
  simp only [finSumFinEquiv_symm_castAdd_local, finSumFinEquiv_symm_natAdd_local, Sum.elim_inl,
    Sum.elim_inr]
  rfl

/-- Partitioned `∂Ω₁` (north) trace operator `e_{∂Ω₁}` (eq. `23`). -/
def bdry1Extract {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    Matrix (Fin (m + m)) (Fin Nhat) ℝ :=
  stackRows (liftedFaceExtract (twoBlockPairEquiv m) (0, .north) * D.toMultiBlockGrid.E)
    (liftedFaceExtract (twoBlockPairEquiv m) (1, .north) * D.toMultiBlockGrid.E)

theorem bdry1Extract_def {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) : D.bdry1Extract =
    stackRows (liftedFaceExtract (twoBlockPairEquiv m) (0, .north) * D.toMultiBlockGrid.E)
      (liftedFaceExtract (twoBlockPairEquiv m) (1, .north) * D.toMultiBlockGrid.E) := rfl

/-- Partitioned `∂Ω₁` (north) normal derivative operator `d_{∂Ω₁}` (eq. `23`). -/
noncomputable def bdry1NormalDeriv {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    Matrix (Fin (m + m)) (Fin Nhat) ℝ :=
  stackRows (liftedNormalDeriv (twoBlockPairEquiv m) D.toMultiBlockGrid.blocks (0, .north) *
      D.toMultiBlockGrid.E)
    (liftedNormalDeriv (twoBlockPairEquiv m) D.toMultiBlockGrid.blocks (1, .north) *
      D.toMultiBlockGrid.E)

theorem bdry1NormalDeriv_def {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) : D.bdry1NormalDeriv =
    stackRows (liftedNormalDeriv (twoBlockPairEquiv m) D.toMultiBlockGrid.blocks (0, .north) *
        D.toMultiBlockGrid.E)
      (liftedNormalDeriv (twoBlockPairEquiv m) D.toMultiBlockGrid.blocks (1, .north) *
        D.toMultiBlockGrid.E) := rfl

/-- Partitioned `∂Ω₁` (north) boundary quadrature `H_{∂Ω₁}` (eq. `23`). -/
noncomputable def bdry1Norm {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    Matrix (Fin (m + m)) (Fin (m + m)) ℝ :=
  stackDiag (faceNormNorth D.left.ω D.left.D₁ D.left.x D.left.y)
    (faceNormNorth D.right.ω D.right.D₁ D.right.x D.right.y)

theorem bdry1Norm_def {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) : D.bdry1Norm =
    stackDiag (faceNormNorth D.left.ω D.left.D₁ D.left.x D.left.y)
      (faceNormNorth D.right.ω D.right.D₁ D.right.x D.right.y) := rfl

/-- Partitioned `∂Ω₂` (south) trace operator `e_{∂Ω₂}` (eq. `23`). -/
def bdry2Extract {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    Matrix (Fin (m + m)) (Fin Nhat) ℝ :=
  stackRows (liftedFaceExtract (twoBlockPairEquiv m) (0, .south) * D.toMultiBlockGrid.E)
    (liftedFaceExtract (twoBlockPairEquiv m) (1, .south) * D.toMultiBlockGrid.E)

theorem bdry2Extract_def {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) : D.bdry2Extract =
    stackRows (liftedFaceExtract (twoBlockPairEquiv m) (0, .south) * D.toMultiBlockGrid.E)
      (liftedFaceExtract (twoBlockPairEquiv m) (1, .south) * D.toMultiBlockGrid.E) := rfl

/-- Partitioned `∂Ω₂` (south) normal derivative operator `d_{∂Ω₂}` (eq. `23`). -/
noncomputable def bdry2NormalDeriv {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    Matrix (Fin (m + m)) (Fin Nhat) ℝ :=
  stackRows (liftedNormalDeriv (twoBlockPairEquiv m) D.toMultiBlockGrid.blocks (0, .south) *
      D.toMultiBlockGrid.E)
    (liftedNormalDeriv (twoBlockPairEquiv m) D.toMultiBlockGrid.blocks (1, .south) *
      D.toMultiBlockGrid.E)

theorem bdry2NormalDeriv_def {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) : D.bdry2NormalDeriv =
    stackRows (liftedNormalDeriv (twoBlockPairEquiv m) D.toMultiBlockGrid.blocks (0, .south) *
        D.toMultiBlockGrid.E)
      (liftedNormalDeriv (twoBlockPairEquiv m) D.toMultiBlockGrid.blocks (1, .south) *
        D.toMultiBlockGrid.E) := rfl

/-- Partitioned `∂Ω₂` (south) boundary quadrature `H_{∂Ω₂}` (eq. `23`). -/
noncomputable def bdry2Norm {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    Matrix (Fin (m + m)) (Fin (m + m)) ℝ :=
  stackDiag (faceNormSouth D.left.ω D.left.D₁ D.left.x D.left.y)
    (faceNormSouth D.right.ω D.right.D₁ D.right.x D.right.y)

theorem bdry2Norm_def {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) : D.bdry2Norm =
    stackDiag (faceNormSouth D.left.ω D.left.D₁ D.left.x D.left.y)
      (faceNormSouth D.right.ω D.right.D₁ D.right.x D.right.y) := rfl

/-- Partitioned `∂Ω₃` (west of left & east of right) trace operator `e_{∂Ω₃}` (eq. `23`). -/
def bdry3Extract {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    Matrix (Fin (m + m)) (Fin Nhat) ℝ :=
  stackRows (liftedFaceExtract (twoBlockPairEquiv m) (0, .west) * D.toMultiBlockGrid.E)
    (liftedFaceExtract (twoBlockPairEquiv m) (1, .east) * D.toMultiBlockGrid.E)

theorem bdry3Extract_def {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) : D.bdry3Extract =
    stackRows (liftedFaceExtract (twoBlockPairEquiv m) (0, .west) * D.toMultiBlockGrid.E)
      (liftedFaceExtract (twoBlockPairEquiv m) (1, .east) * D.toMultiBlockGrid.E) := rfl

/-- Partitioned `∂Ω₃` (side boundaries) normal derivative operator `d_{∂Ω₃}` (eq. `23`). -/
noncomputable def bdry3NormalDeriv {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    Matrix (Fin (m + m)) (Fin Nhat) ℝ :=
  stackRows (liftedNormalDeriv (twoBlockPairEquiv m) D.toMultiBlockGrid.blocks (0, .west) *
      D.toMultiBlockGrid.E)
    (liftedNormalDeriv (twoBlockPairEquiv m) D.toMultiBlockGrid.blocks (1, .east) *
      D.toMultiBlockGrid.E)

theorem bdry3NormalDeriv_def {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) : D.bdry3NormalDeriv =
    stackRows (liftedNormalDeriv (twoBlockPairEquiv m) D.toMultiBlockGrid.blocks (0, .west) *
        D.toMultiBlockGrid.E)
      (liftedNormalDeriv (twoBlockPairEquiv m) D.toMultiBlockGrid.blocks (1, .east) *
        D.toMultiBlockGrid.E) := rfl

/-- Partitioned `∂Ω₃` (side boundaries) boundary quadrature `H_{∂Ω₃}` (eq. `23`). -/
noncomputable def bdry3Norm {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    Matrix (Fin (m + m)) (Fin (m + m)) ℝ :=
  stackDiag (faceNormWest D.left.ω D.left.D₁ D.left.x D.left.y)
    (faceNormEast D.right.ω D.right.D₁ D.right.x D.right.y)

theorem bdry3Norm_def {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) : D.bdry3Norm =
    stackDiag (faceNormWest D.left.ω D.left.D₁ D.left.x D.left.y)
      (faceNormEast D.right.ω D.right.D₁ D.right.x D.right.y) := rfl

private lemma stackDiag_posDef {m : ℕ} {H₁ H₂ : Matrix (Fin m) (Fin m) ℝ}
    (h1 : H₁.PosDef) (h2 : H₂.PosDef) : (stackDiag H₁ H₂).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨?_, ?_⟩
  · ext k l; simp only [Matrix.conjTranspose_apply, star_trivial, stackDiag_def, Matrix.of_apply]
    rcases finSumFinEquiv.symm k with i | i <;> rcases finSumFinEquiv.symm l with j | j
    · simpa using h1.isHermitian.apply i j
    · rfl
    · rfl
    · simpa using h2.isHermitian.apply i j
  · intro x hx
    set y : Fin m ⊕ Fin m → ℝ := fun s ↦ x (finSumFinEquiv s)
    have hy : y ≠ 0 := fun h ↦ hx (by ext k; simpa [y] using congr_fun h (finSumFinEquiv.symm k))
    have hx' : x = Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) ∘ finSumFinEquiv.symm := by
      ext k; simp only [Function.comp_apply, y]
      cases hk : finSumFinEquiv.symm k <;> simp [← hk]
    have hquad : star x ⬝ᵥ (stackDiag H₁ H₂ *ᵥ x) =
        star (y ∘ Sum.inl) ⬝ᵥ (H₁ *ᵥ (y ∘ Sum.inl)) +
          star (y ∘ Sum.inr) ⬝ᵥ (H₂ *ᵥ (y ∘ Sum.inr)) := by
      conv_lhs => rw [hx']
      simp only [star_trivial, dotProduct, Function.comp_apply]
      simp_rw [stackDiag_mulVec]
      rw [Fin.sum_univ_add]
      simp only [finSumFinEquiv_symm_castAdd_local, finSumFinEquiv_symm_natAdd_local, Sum.elim_inl,
        Sum.elim_inr]
      rfl
    rw [hquad]
    by_cases hL : y ∘ Sum.inl = 0
    · have hR : y ∘ Sum.inr ≠ 0 := fun hr ↦ hy (by
        ext s; cases s with | inl i => exact congr_fun hL i | inr i => exact congr_fun hr i)
      simpa [hL] using h2.dotProduct_mulVec_pos hR
    · have hp1 := h1.dotProduct_mulVec_pos hL
      have hp2 : 0 ≤ star (y ∘ Sum.inr) ⬝ᵥ (H₂ *ᵥ (y ∘ Sum.inr)) :=
        h2.posSemidef.dotProduct_mulVec_nonneg _
      linarith

private lemma faceNorm_posDef_of_block {m : ℕ} (hm : 2 ≤ m) {B : CurvilinearBlock m}
    (hω : ∀ i, 0 < B.ω i) (hJ : ∀ ij, 0 < B.jacobian ij) (f : BlockFace) :
    (f.faceNorm B.ω B.D₁ B.x B.y).PosDef := by
  have hm0 : 0 < m := by omega
  have h1 : ∀ ij, 0 < boundaryScale1 B.D₁ B.x B.y ij :=
    fun ij ↦ boundaryScale1_pos_of_jacobian_ne_zero (hJ ij).ne'
  have h2 : ∀ ij, 0 < boundaryScale2 B.D₁ B.x B.y ij :=
    fun ij ↦ boundaryScale2_pos_of_jacobian_ne_zero (hJ ij).ne'
  cases f <;> simp only [BlockFace.faceNorm_def]
  · rw [faceNormWest_def, Matrix.posDef_diagonal_iff]; intro j
    rw [faceWest_mulVec hm0]; exact mul_pos (hω j) (h2 _)
  · rw [faceNormEast_def, Matrix.posDef_diagonal_iff]; intro j
    rw [faceEast_mulVec hm0]; exact mul_pos (hω j) (h2 _)
  · rw [faceNormSouth_def, Matrix.posDef_diagonal_iff]; intro i
    rw [faceSouth_mulVec hm0]; exact mul_pos (hω i) (h1 _)
  · rw [faceNormNorth_def, Matrix.posDef_diagonal_iff]; intro i
    rw [faceNorth_mulVec hm0]; exact mul_pos (hω i) (h1 _)

/-- Positive definiteness of `D.bdry1Norm`, `D.bdry2Norm`, and `D.bdry3Norm` for a conforming
two-block domain. -/
theorem bdryNorm_posDef {m Nhat : ℕ} {D : TwoBlockDomain m Nhat} (hD : IsTwoBlockConforming D) :
    D.bdry1Norm.PosDef ∧ D.bdry2Norm.PosDef ∧ D.bdry3Norm.PosDef := by
  have hωR : ∀ i, 0 < D.right.ω i := fun i ↦ by rw [hD.2.2.1]; exact hD.2.2.2.2.1 i
  refine ⟨stackDiag_posDef ?_ ?_, stackDiag_posDef ?_ ?_, stackDiag_posDef ?_ ?_⟩
  · exact faceNorm_posDef_of_block hD.1 hD.2.2.2.2.1 hD.2.2.2.2.2.1 .north
  · exact faceNorm_posDef_of_block hD.1 hωR hD.2.2.2.2.2.2.1 .north
  · exact faceNorm_posDef_of_block hD.1 hD.2.2.2.2.1 hD.2.2.2.2.2.1 .south
  · exact faceNorm_posDef_of_block hD.1 hωR hD.2.2.2.2.2.2.1 .south
  · exact faceNorm_posDef_of_block hD.1 hD.2.2.2.2.1 hD.2.2.2.2.2.1 .west
  · exact faceNorm_posDef_of_block hD.1 hωR hD.2.2.2.2.2.2.1 .east

/-- One-sided SAT-modified unmerged Laplace operator `D̃_L⁺` (eq. `24`):
`D_L⁺ - (H_Ω⁺)⁻¹ * [(e_e^{(l)})ᵀ H_e^{(l)} d_e^{(l)}, (e_e^{(l)})ᵀ H_e^{(l)} d_w^{(r)}; 0, 0]`.
-/
noncomputable def oneSidedModifiedLaplacian {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    Matrix (Fin (m * m + m * m)) (Fin (m * m + m * m)) ℝ :=
  let G := D.toMultiBlockGrid
  let eL := liftedFaceExtract (twoBlockPairEquiv m) (0, .east)
  let HL := faceNormEast D.left.ω D.left.D₁ D.left.x D.left.y
  let dL := liftedNormalDeriv (twoBlockPairEquiv m) G.blocks (0, .east)
  let dR := liftedNormalDeriv (twoBlockPairEquiv m) G.blocks (1, .west)
  G.physLaplacianPlus - G.volumeNormPlus⁻¹ * (eLᵀ * HL * (dL + dR))

theorem oneSidedModifiedLaplacian_def {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    D.oneSidedModifiedLaplacian = let G := D.toMultiBlockGrid
      let eL := liftedFaceExtract (twoBlockPairEquiv m) (0, .east)
      let HL := faceNormEast D.left.ω D.left.D₁ D.left.x D.left.y
      let dL := liftedNormalDeriv (twoBlockPairEquiv m) G.blocks (0, .east)
      let dR := liftedNormalDeriv (twoBlockPairEquiv m) G.blocks (1, .west)
      G.physLaplacianPlus - G.volumeNormPlus⁻¹ * (eLᵀ * HL * (dL + dR)) := rfl

private lemma oneSidedSAT_entry_diag {m : ℕ} (HL : Matrix (Fin m) (Fin m) ℝ)
    (A B : Matrix (Fin m) (Fin m × Fin m) ℝ) (bA bB : Fin 2) (ij kl : Fin m × Fin m) :
    ((A * blockRestr (twoBlockPairEquiv m) bA)ᵀ * HL *
        (B * blockRestr (twoBlockPairEquiv m) bB))
      (twoBlockPairEquiv m ⟨bA, ij⟩) (twoBlockPairEquiv m ⟨bB, kl⟩) = (Aᵀ * HL * B) ij kl := by
  have hre : (A * blockRestr (twoBlockPairEquiv m) bA)ᵀ * HL *
        (B * blockRestr (twoBlockPairEquiv m) bB) =
      (blockRestr (twoBlockPairEquiv m) bA)ᵀ * (Aᵀ * HL * B) *
        blockRestr (twoBlockPairEquiv m) bB := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [hre, Matrix.mul_apply, Finset.sum_eq_single kl]
  · simp only [blockRestr_apply, ↓reduceIte, mul_one, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_eq_single ij]
    · simp
    · intro r _ hr; simp [hr]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro c _ hc; simp [blockRestr_apply, hc]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma oneSidedSAT_entry_zero {m : ℕ} (HL : Matrix (Fin m) (Fin m) ℝ)
    (A B : Matrix (Fin m) (Fin m × Fin m) ℝ) (bA bB : Fin 2)
    (p q : Fin (m * m + m * m))
    (hne : ((twoBlockPairEquiv m).symm p).1 ≠ bA ∨ ((twoBlockPairEquiv m).symm q).1 ≠ bB) :
    ((A * blockRestr (twoBlockPairEquiv m) bA)ᵀ * HL *
        (B * blockRestr (twoBlockPairEquiv m) bB)) p q = 0 := by
  have hre : (A * blockRestr (twoBlockPairEquiv m) bA)ᵀ * HL *
        (B * blockRestr (twoBlockPairEquiv m) bB) =
      (blockRestr (twoBlockPairEquiv m) bA)ᵀ * (Aᵀ * HL * B) *
        blockRestr (twoBlockPairEquiv m) bB := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [hre, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [Matrix.mul_apply]
  rcases hne with hA | hB
  · refine mul_eq_zero_of_left (Finset.sum_eq_zero fun r _ ↦ ?_) _
    rw [Matrix.transpose_apply, blockRestr_apply]
    split_ifs with h
    · exfalso; apply hA; rw [← h, Equiv.symm_apply_apply]
    · exact zero_mul _
  · rw [blockRestr_apply]
    split_ifs with h
    · exfalso; apply hB; rw [← h, Equiv.symm_apply_apply]
    · exact mul_zero _

/-- Exact `2 × 2` block-matrix form of the one-sided SAT term in eq. `(24)`. -/
theorem oneSidedSAT_eq_fromBlocks {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    let eL := liftedFaceExtract (twoBlockPairEquiv m) (0, .east)
    let HL := faceNormEast D.left.ω D.left.D₁ D.left.x D.left.y
    let dL := liftedNormalDeriv (twoBlockPairEquiv m) D.toMultiBlockGrid.blocks (0, .east)
    let dR := liftedNormalDeriv (twoBlockPairEquiv m) D.toMultiBlockGrid.blocks (1, .west)
    eLᵀ * HL * (dL + dR) = Matrix.reindex (twoBlockSumEquiv m) (twoBlockSumEquiv m)
      (Matrix.fromBlocks
        ((faceEast m)ᵀ * HL * normalDerivEast D.left.D₁ D.left.x D.left.y)
        ((faceEast m)ᵀ * HL * normalDerivWest D.right.D₁ D.right.x D.right.y) 0 0) := by
  intro eL HL dL dR
  ext p q; rw [Matrix.mul_add, Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  change ((faceEast m * blockRestr (twoBlockPairEquiv m) 0)ᵀ * HL *
      (normalDerivEast D.left.D₁ D.left.x D.left.y *
        blockRestr (twoBlockPairEquiv m) 0)) p q +
    ((faceEast m * blockRestr (twoBlockPairEquiv m) 0)ᵀ * HL *
      (normalDerivWest D.right.D₁ D.right.x D.right.y *
        blockRestr (twoBlockPairEquiv m) 1)) p q = _
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  cases hps : (twoBlockSumEquiv m).symm p with
  | inl ij =>
    have hp : p = twoBlockPairEquiv m ⟨0, ij⟩ :=
      ((twoBlockSumEquiv m).symm_apply_eq.mp hps).trans (twoBlockPairEquiv_inl m ij).symm
    cases hqs : (twoBlockSumEquiv m).symm q with
    | inl kl =>
      have hq : q = twoBlockPairEquiv m ⟨0, kl⟩ :=
        ((twoBlockSumEquiv m).symm_apply_eq.mp hqs).trans (twoBlockPairEquiv_inl m kl).symm
      have hz := oneSidedSAT_entry_zero HL (faceEast m)
        (normalDerivWest D.right.D₁ D.right.x D.right.y) 0 1 p q
        (Or.inr (by rw [hq, Equiv.symm_apply_apply]; exact h01))
      rw [hz, add_zero, hp, hq, oneSidedSAT_entry_diag]
      exact (Matrix.fromBlocks_apply₁₁ _ _ _ _ ij kl).symm
    | inr kl =>
      have hq : q = twoBlockPairEquiv m ⟨1, kl⟩ :=
        ((twoBlockSumEquiv m).symm_apply_eq.mp hqs).trans (twoBlockPairEquiv_inr m kl).symm
      have hz := oneSidedSAT_entry_zero HL (faceEast m)
        (normalDerivEast D.left.D₁ D.left.x D.left.y) 0 0 p q
        (Or.inr (by rw [hq, Equiv.symm_apply_apply]; exact h10))
      rw [hz, zero_add, hp, hq, oneSidedSAT_entry_diag]
      exact (Matrix.fromBlocks_apply₁₂ _ _ _ _ ij kl).symm
  | inr ij =>
    have hp : p = twoBlockPairEquiv m ⟨1, ij⟩ :=
      ((twoBlockSumEquiv m).symm_apply_eq.mp hps).trans (twoBlockPairEquiv_inr m ij).symm
    have hne : ((twoBlockPairEquiv m).symm p).1 ≠ 0 := by
      rw [hp, Equiv.symm_apply_apply]; exact h10
    have hz1 := oneSidedSAT_entry_zero HL (faceEast m)
      (normalDerivEast D.left.D₁ D.left.x D.left.y) 0 0 p q (Or.inl hne)
    have hz2 := oneSidedSAT_entry_zero HL (faceEast m)
      (normalDerivWest D.right.D₁ D.right.x D.right.y) 0 1 p q (Or.inl hne)
    rw [hz1, hz2, add_zero]
    cases hqs : (twoBlockSumEquiv m).symm q with
    | inl kl => rw [Matrix.fromBlocks_apply₂₁]; rfl
    | inr kl => rw [Matrix.fromBlocks_apply₂₂]; rfl

/-- Reduced two-block continuous SBP Laplace operator built from the one-sided SAT (eqs. `24–25`).
-/
noncomputable def oneSidedReducedLaplacian {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    Matrix (Fin Nhat) (Fin Nhat) ℝ :=
  let G := D.toMultiBlockGrid
  reducedLaplacian G.reducedVolumeNorm G.E G.volumeNormPlus D.oneSidedModifiedLaplacian

theorem oneSidedReducedLaplacian_def {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    D.oneSidedReducedLaplacian = let G := D.toMultiBlockGrid
      reducedLaplacian G.reducedVolumeNorm G.E G.volumeNormPlus D.oneSidedModifiedLaplacian := rfl

/-- **Exact equivalence of one-sided eq. `(24)` and symmetric `1/2`-SAT reduced Laplacians**:
although `D̃_L⁺` in eq. `(24)` applies the interface SAT purely to the left block, projecting onto
the deduplicated continuous space via `H_Ω⁻¹ Eᵀ H_Ω⁺ (·) E` yields the exact same reduced
operator `D_L` as the symmetric multi-block SAT. -/
theorem oneSidedReducedLaplacian_eq_reducedLaplacian {m Nhat : ℕ} {D : TwoBlockDomain m Nhat}
    (hD : IsTwoBlockConforming D) :
    D.oneSidedReducedLaplacian = D.toMultiBlockGrid.reducedLaplacian := by
  set G := D.toMultiBlockGrid
  have hG := toMultiBlockGrid_conforming hD
  have hHΩ := G.reducedVolumeNorm_posDef hG
  have hHP := G.volumeNormPlus_posDef hG
  have hHP_inv : G.volumeNormPlus * G.volumeNormPlus⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hHP.det_pos.ne')
  have hHΩ_inv : G.reducedVolumeNorm⁻¹ * G.reducedVolumeNorm = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hHΩ.det_pos.ne')
  have hprod : G.reducedVolumeNorm * D.oneSidedReducedLaplacian =
      G.reducedVolumeNorm * G.reducedLaplacian := by
    ext j k
    have hj : (Pi.single j (1 : ℝ) : Fin Nhat → ℝ) ⬝ᵥ
          (G.reducedVolumeNorm *ᵥ (D.oneSidedReducedLaplacian *ᵥ Pi.single k 1)) =
        (Pi.single j (1 : ℝ) : Fin Nhat → ℝ) ⬝ᵥ
          (G.reducedVolumeNorm *ᵥ (G.reducedLaplacian *ᵥ Pi.single k 1)) := by
      rw [oneSidedReducedLaplacian_def, MultiBlockGrid.reducedLaplacian_def,
        dotProduct_reducedLaplacian hHΩ, dotProduct_reducedLaplacian hHΩ]
      set uP := G.E *ᵥ (Pi.single j (1 : ℝ) : Fin Nhat → ℝ)
      set vP := G.E *ᵥ (Pi.single k (1 : ℝ) : Fin Nhat → ℝ)
      let eL : Matrix (Fin m) (Fin (m * m + m * m)) ℝ :=
        liftedFaceExtract (twoBlockPairEquiv m) (0, .east)
      let eR : Matrix (Fin m) (Fin (m * m + m * m)) ℝ :=
        liftedFaceExtract (twoBlockPairEquiv m) (1, .west)
      let dL : Matrix (Fin m) (Fin (m * m + m * m)) ℝ :=
        liftedNormalDeriv (twoBlockPairEquiv m) D.toMultiBlockGrid.blocks (0, .east)
      let dR : Matrix (Fin m) (Fin (m * m + m * m)) ℝ :=
        liftedNormalDeriv (twoBlockPairEquiv m) D.toMultiBlockGrid.blocks (1, .west)
      let HL : Matrix (Fin m) (Fin m) ℝ := faceNormEast D.left.ω D.left.D₁ D.left.x D.left.y
      let HR : Matrix (Fin m) (Fin m) ℝ := faceNormWest D.right.ω D.right.D₁ D.right.x D.right.y
      have hF : ∀ (e : Matrix (Fin m) (Fin (m * m + m * m)) ℝ) (H : Matrix (Fin m) (Fin m) ℝ)
          (d : Matrix (Fin m) (Fin (m * m + m * m)) ℝ),
          uP ⬝ᵥ ((eᵀ * H * d) *ᵥ vP) = (e *ᵥ uP) ⬝ᵥ (H *ᵥ (d *ᵥ vP)) := fun e H d ↦ by
        rw [Matrix.mul_assoc eᵀ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      have h_one : uP ⬝ᵥ (G.volumeNormPlus *ᵥ (D.oneSidedModifiedLaplacian *ᵥ vP)) =
          uP ⬝ᵥ (G.volumeNormPlus *ᵥ (G.physLaplacianPlus *ᵥ vP)) -
            (eL *ᵥ uP) ⬝ᵥ (HL *ᵥ ((dL + dR) *ᵥ vP)) := by
        rw [oneSidedModifiedLaplacian_def]
        change uP ⬝ᵥ (G.volumeNormPlus *ᵥ
            ((G.physLaplacianPlus - G.volumeNormPlus⁻¹ * (eLᵀ * HL * (dL + dR))) *ᵥ vP)) = _
        rw [Matrix.sub_mulVec, Matrix.mulVec_sub, dotProduct_sub]
        have hmul : G.volumeNormPlus *ᵥ ((G.volumeNormPlus⁻¹ * (eLᵀ * HL * (dL + dR))) *ᵥ vP) =
            (eLᵀ * HL * (dL + dR)) *ᵥ vP := by
          rw [Matrix.mulVec_mulVec vP, ← Matrix.mul_assoc G.volumeNormPlus, hHP_inv, Matrix.one_mul]
        rw [hmul, hF eL HL (dL + dR)]
      have h_sym : uP ⬝ᵥ (G.volumeNormPlus *ᵥ (multiBlockModifiedLaplacian G *ᵥ vP)) =
          uP ⬝ᵥ (G.volumeNormPlus *ᵥ (G.physLaplacianPlus *ᵥ vP)) -
            (1 / 2 : ℝ) * ((eL *ᵥ uP) ⬝ᵥ (HL *ᵥ ((dL + dR) *ᵥ vP)) +
              (eR *ᵥ uP) ⬝ᵥ (HR *ᵥ ((dL + dR) *ᵥ vP))) := by
        have hsat : G.volumeNormPlus *ᵥ (G.interfaceSAT 0 *ᵥ vP) =
            (eLᵀ * HL * (dL + dR) + eRᵀ * HR * (dL + dR)) *ᵥ vP := by
          rw [MultiBlockGrid.interfaceSAT_def]
          change G.volumeNormPlus *ᵥ ((G.volumeNormPlus⁻¹ *
              (eLᵀ * HL * (dL + permMatrix (Equiv.refl (Fin m)) * dR) +
                eRᵀ * HR * ((permMatrix (Equiv.refl (Fin m)))ᵀ * dL + dR))) *ᵥ vP) = _
          have hrefl : permMatrix (Equiv.refl (Fin m)) = 1 := by ext a b; rfl
          rw [hrefl, Matrix.one_mul, Matrix.transpose_one, Matrix.one_mul,
            Matrix.mulVec_mulVec vP, ← Matrix.mul_assoc G.volumeNormPlus, hHP_inv, Matrix.one_mul]
        rw [multiBlockModifiedLaplacian_def, Matrix.sub_mulVec, Matrix.mulVec_sub, dotProduct_sub,
          Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
          Fin.sum_univ_one]
        change _ - (1 / 2 : ℝ) * (uP ⬝ᵥ (G.volumeNormPlus *ᵥ (G.interfaceSAT 0 *ᵥ vP))) = _
        rw [hsat, Matrix.add_mulVec, dotProduct_add, hF eL HL (dL + dR), hF eR HR (dL + dR)]
      have he_eq : eL *ᵥ uP = eR *ᵥ uP := by
        have hm0 : 0 < m := by have := hD.1; omega
        ext a
        change ((faceEast m * blockRestr (twoBlockPairEquiv m) 0) *ᵥ
            (embeddingMatrix D.φ *ᵥ Pi.single j 1)) a =
          ((faceWest m * blockRestr (twoBlockPairEquiv m) 1) *ᵥ
            (embeddingMatrix D.φ *ᵥ Pi.single j 1)) a
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
        simp_rw [faceEast_mul_blockRestr_two hm0 a, faceWest_mul_blockRestr_two hm0 a]
        rw [Finset.sum_eq_single (twoBlockPairEquiv m ⟨0, (⟨m - 1, Nat.sub_lt hm0 one_pos⟩, a)⟩),
          Finset.sum_eq_single (twoBlockPairEquiv m ⟨1, (⟨0, hm0⟩, a)⟩)]
        · simp only [↓reduceIte, one_mul, embeddingMatrix_mulVec,
            hD.2.2.2.2.2.2.2.2.2.2 hm0 a]
        · intro b _ hb; simp [eq_comm, hb]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro b _ hb; simp [eq_comm, hb]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hHL : HL = HR := interfaceQuadrature_eq hD
      rw [h_one, h_sym, he_eq, hHL]
      have hid : (eR *ᵥ uP) ⬝ᵥ (HR *ᵥ ((dL + dR) *ᵥ vP)) =
          (eR *ᵥ uP) ⬝ᵥ (HR *ᵥ ((dL + dR) *ᵥ vP)) := rfl
      linarith
    simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
    exact hj
  calc D.oneSidedReducedLaplacian
      = (G.reducedVolumeNorm⁻¹ * G.reducedVolumeNorm) * D.oneSidedReducedLaplacian := by
          rw [hHΩ_inv, Matrix.one_mul]
    _ = G.reducedVolumeNorm⁻¹ * (G.reducedVolumeNorm * D.oneSidedReducedLaplacian) :=
          Matrix.mul_assoc _ _ _
    _ = G.reducedVolumeNorm⁻¹ * (G.reducedVolumeNorm * G.reducedLaplacian) := by rw [hprod]
    _ = (G.reducedVolumeNorm⁻¹ * G.reducedVolumeNorm) * G.reducedLaplacian :=
          (Matrix.mul_assoc _ _ _).symm
    _ = G.reducedLaplacian := by rw [hHΩ_inv, Matrix.one_mul]

/-- **Lemma 1** (`\label{lemma: lapl_sbp_prop}`, eqs. `25–28`): the two-block reduced continuous
SBP Laplacian `D_L` built with the one-sided SAT (eq. `24`) satisfies the global discrete
Green's first identity partitioned across `∂Ω₁`, `∂Ω₂`, `∂Ω₃`. -/
theorem twoBlock_lemma1 {m Nhat : ℕ} {D : TwoBlockDomain m Nhat} (hD : IsTwoBlockConforming D)
    (u v : Fin Nhat → ℝ) :
    let G := D.toMultiBlockGrid
    sbpInner G.reducedVolumeNorm u (D.oneSidedReducedLaplacian *ᵥ v) =
      -sbpInner G.volumeNormPlus (G.physDxPlus *ᵥ (G.E *ᵥ u)) (G.physDxPlus *ᵥ (G.E *ᵥ v)) -
        sbpInner G.volumeNormPlus (G.physDyPlus *ᵥ (G.E *ᵥ u)) (G.physDyPlus *ᵥ (G.E *ᵥ v)) +
        (sbpInner D.bdry1Norm (D.bdry1Extract *ᵥ u) (D.bdry1NormalDeriv *ᵥ v) +
          sbpInner D.bdry2Norm (D.bdry2Extract *ᵥ u) (D.bdry2NormalDeriv *ᵥ v) +
          sbpInner D.bdry3Norm (D.bdry3Extract *ᵥ u) (D.bdry3NormalDeriv *ᵥ v)) := by
  intro G
  have hG := toMultiBlockGrid_conforming hD
  rw [oneSidedReducedLaplacian_eq_reducedLaplacian hD, sbpInner_def,
    multiBlock_discrete_greens_first hG u v]
  have hbf : G.boundaryFaces = {(0, .west), (0, .south), (0, .north),
      (1, .east), (1, .south), (1, .north)} := by
    ext p; rw [MultiBlockGrid.boundaryFaces_def, MultiBlockGrid.interiorFaces_def]
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    dsimp only [G]
    rcases p with ⟨b, f⟩; fin_cases b <;> cases f <;> simp [toMultiBlockGrid_def]
  let term (p : Fin 2 × BlockFace) : ℝ :=
    (liftedFaceExtract G.nodeEquiv p *ᵥ (G.E *ᵥ u)) ⬝ᵥ
      (blockFaceNorm G.blocks p *ᵥ (liftedNormalDeriv G.nodeEquiv G.blocks p *ᵥ (G.E *ᵥ v)))
  have ht0w : term (0, .west) =
      ((liftedFaceExtract (twoBlockPairEquiv m) (0, .west) * G.E) *ᵥ u) ⬝ᵥ
        (faceNormWest D.left.ω D.left.D₁ D.left.x D.left.y *ᵥ
          ((liftedNormalDeriv (twoBlockPairEquiv m) D.toMultiBlockGrid.blocks (0, .west) *
            G.E) *ᵥ v)) := by
    dsimp only [term, G]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; rfl
  have ht0s : term (0, .south) =
      ((liftedFaceExtract (twoBlockPairEquiv m) (0, .south) * G.E) *ᵥ u) ⬝ᵥ
        (faceNormSouth D.left.ω D.left.D₁ D.left.x D.left.y *ᵥ
          ((liftedNormalDeriv (twoBlockPairEquiv m) D.toMultiBlockGrid.blocks (0, .south) *
            G.E) *ᵥ v)) := by
    dsimp only [term, G]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; rfl
  have ht0n : term (0, .north) =
      ((liftedFaceExtract (twoBlockPairEquiv m) (0, .north) * G.E) *ᵥ u) ⬝ᵥ
        (faceNormNorth D.left.ω D.left.D₁ D.left.x D.left.y *ᵥ
          ((liftedNormalDeriv (twoBlockPairEquiv m) D.toMultiBlockGrid.blocks (0, .north) *
            G.E) *ᵥ v)) := by
    dsimp only [term, G]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; rfl
  have ht1e : term (1, .east) =
      ((liftedFaceExtract (twoBlockPairEquiv m) (1, .east) * G.E) *ᵥ u) ⬝ᵥ
        (faceNormEast D.right.ω D.right.D₁ D.right.x D.right.y *ᵥ
          ((liftedNormalDeriv (twoBlockPairEquiv m) D.toMultiBlockGrid.blocks (1, .east) *
            G.E) *ᵥ v)) := by
    dsimp only [term, G]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; rfl
  have ht1s : term (1, .south) =
      ((liftedFaceExtract (twoBlockPairEquiv m) (1, .south) * G.E) *ᵥ u) ⬝ᵥ
        (faceNormSouth D.right.ω D.right.D₁ D.right.x D.right.y *ᵥ
          ((liftedNormalDeriv (twoBlockPairEquiv m) D.toMultiBlockGrid.blocks (1, .south) *
            G.E) *ᵥ v)) := by
    dsimp only [term, G]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; rfl
  have ht1n : term (1, .north) =
      ((liftedFaceExtract (twoBlockPairEquiv m) (1, .north) * G.E) *ᵥ u) ⬝ᵥ
        (faceNormNorth D.right.ω D.right.D₁ D.right.x D.right.y *ᵥ
          ((liftedNormalDeriv (twoBlockPairEquiv m) D.toMultiBlockGrid.blocks (1, .north) *
            G.E) *ᵥ v)) := by
    dsimp only [term, G]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; rfl
  have hsum : ∑ p ∈ G.boundaryFaces, term p =
      sbpInner D.bdry1Norm (D.bdry1Extract *ᵥ u) (D.bdry1NormalDeriv *ᵥ v) +
        sbpInner D.bdry2Norm (D.bdry2Extract *ᵥ u) (D.bdry2NormalDeriv *ᵥ v) +
        sbpInner D.bdry3Norm (D.bdry3Extract *ᵥ u) (D.bdry3NormalDeriv *ᵥ v) := by
    have h6 : ∑ p ∈ G.boundaryFaces, term p =
        term (0, .west) + (term (0, .south) + (term (0, .north) +
          (term (1, .east) + (term (1, .south) + term (1, .north))))) := by
      rw [hbf]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    rw [h6, ht0w, ht0s, ht0n, ht1e, ht1s, ht1n]
    simp only [sbpInner_def, bdry1Extract_def, bdry1NormalDeriv_def, bdry1Norm_def,
      bdry2Extract_def, bdry2NormalDeriv_def, bdry2Norm_def, bdry3Extract_def,
      bdry3NormalDeriv_def, bdry3Norm_def]
    rw [stackRows_dotProduct_stackDiag, stackRows_dotProduct_stackDiag,
      stackRows_dotProduct_stackDiag]
    change _ + (_ + (_ + (_ + (_ + _)))) = _
    ring
  exact congrArg (fun x ↦ -((G.physDxPlus *ᵥ (G.E *ᵥ u)) ⬝ᵥ
      (G.volumeNormPlus *ᵥ (G.physDxPlus *ᵥ (G.E *ᵥ v)))) -
      ((G.physDyPlus *ᵥ (G.E *ᵥ u)) ⬝ᵥ
        (G.volumeNormPlus *ᵥ (G.physDyPlus *ᵥ (G.E *ᵥ v)))) + x) hsum

/-- General `K`-block discrete Green's first identity
(eq. `34`): for any conforming `MultiBlockGrid`,
`(u, D_L v)_{H_Ω} = -(D_x⁺ E u, D_x⁺ E v)_{H_Ω⁺} - (D_y⁺ E u, D_y⁺ E v)_{H_Ω⁺} +
⟨e_{∂Ω} u, d_{∂Ω} v⟩_{H_{∂Ω}}`. -/
theorem generalMultiBlock_greensFirstIdentity {K N Nhat R : ℕ} {G : MultiBlockGrid K N Nhat R}
    (hG : IsConformingMultiBlock G) (u v : Fin Nhat → ℝ) :
    sbpInner G.reducedVolumeNorm u (G.reducedLaplacian *ᵥ v) =
      -sbpInner G.volumeNormPlus (G.physDxPlus *ᵥ (G.E *ᵥ u)) (G.physDxPlus *ᵥ (G.E *ᵥ v)) -
        sbpInner G.volumeNormPlus (G.physDyPlus *ᵥ (G.E *ᵥ u)) (G.physDyPlus *ᵥ (G.E *ᵥ v)) +
        sbpInner (subsetBdryNorm G G.boundaryFaces) (subsetBdryExtract G G.boundaryFaces *ᵥ u)
          (subsetBdryNormalDeriv G G.boundaryFaces *ᵥ v) :=
  multiBlock_discrete_greens_first_stacked hG u v

end TwoBlockDomain

end Papers.arxiv_2404_09050
