module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Shanpu Shen, Yumeng Zhang, Bruno
   Clerckx, "Channel Estimation and Beamforming for Beyond Diagonal Reconfigurable Intelligent
   Surfaces", arXiv:2403.18087 (v1), https://arxiv.org/abs/2403.18087v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Papers.arxiv_2403_18087.LeastSquaresEstimation

/-!
# Orthogonal Training Design, Kronecker Decoupling, and Multi-Sector Extension

Formalizes the block-periodic pilot/BD-RIS decoupling, two-stage Kronecker design (Lemma 2),
circular-shift base matrix construction (Theorem 1), explicit DFT and Hadamard instantiations
achieving the minimum LS estimation MSE, multi-user scaling (FDMA/CDM and TDD), and
hybrid/multi-sector BD-RIS channel estimation from Section III-B2, Section III-D, Section III-E,
Appendix B, and Appendix C of Li, Shen, Zhang, and Clerckx (`arXiv:2403.18087v1`).

## Main declarations
* `Papers.arxiv_2403_18087.blockPeriodicTilePattern` and
  `Papers.arxiv_2403_18087.blockPeriodicPilot`: block-periodic training schedule over
  $\mathcal{S} \times \mathcal{K}$.
* `Papers.arxiv_2403_18087.blockPeriodic_gram_eq`: Kronecker factorization
  $\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}} = K (\mathbf{\Phi}^H \mathbf{\Phi}) \otimes
  \mathbf{I}_{NK}$.
* `Papers.arxiv_2403_18087.lemma2_kronecker_decoupling`: Kronecker decomposition
  $\mathbf{\Phi} = \mathbf{A} \otimes \breve{\mathbf{\Phi}}$ preserving inter-row
  orthogonality and intra-tile unitarity.
* `Papers.arxiv_2403_18087.circShiftBlockVec`, `Papers.arxiv_2403_18087.brevePhi`, and
  `Papers.arxiv_2403_18087.theorem1_base_matrix_construction`: circular-shift base construction
  from two scaled-unitary matrices $\mathbf{Z}_1, \mathbf{Z}_2$.
* `Papers.arxiv_2403_18087.dftMatrix`,
  `Papers.arxiv_2403_18087.dftTrainingDesign_achieves_min_mse`,
  `Papers.arxiv_2403_18087.exists_hadamard_pow_two`, and
  `Papers.arxiv_2403_18087.hadamardTrainingDesign_achieves_min_mse`: explicit DFT and Mathlib
  `Matrix.IsHadamard` designs attaining
  $\mathrm{tr}((\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}})^{-1}) = N\bar{M}$, together
  with `Papers.arxiv_2403_18087.multiUser_dftTrainingDesign_achieves_min_mse` and
  `Papers.arxiv_2403_18087.multiUser_tdd_dftTrainingDesign_achieves_min_mse`.
* `Papers.arxiv_2403_18087.IsMultiSectorUnitary`,
  `Papers.arxiv_2403_18087.multiSectorUplinkUserChannel`,
  `Papers.arxiv_2403_18087.successiveSectorUplink_eq_tile_sum`,
  `Papers.arxiv_2403_18087.multiSectorTrainingOverhead_eq`,
  `Papers.arxiv_2403_18087.multiSector_dftTraining_achieves_min_mse`, and
  `Papers.arxiv_2403_18087.multiSector_dftTraining_achieves_min_mse_of_iIndepFun`:
  hybrid/multi-sector constraint, successive sector-by-sector estimation synthesis with
  continuous $\mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$ Bochner-integral MSE, and total
  training overhead.

## Source correspondence
* `V10.tex` (`sec:CE`, Eqs. `(15)`–`(23)`, Lemma 2, Theorem 1,
  Remark 3, Remark 4, Appendix B, Appendix C).

## Formalization Notes
None in this section.
-/

public section

namespace Papers.arxiv_2403_18087

open scoped Kronecker Matrix ComplexOrder

section BlockPeriodicTraining

variable {N K Mbar G₂ S : Type*}

/-- Periodic tile pattern assignment $\bar{\mathbf{\Phi}}_{(s,k)} = \mathbf{\Phi}_s$ repeated
$K$ times within each block $s \in \mathcal{S}$. -/
def blockPeriodicTilePattern (Φblock : S → G₂ → Matrix Mbar Mbar ℂ) :
    S × K → G₂ → Matrix Mbar Mbar ℂ :=
  fun sk ↦ Φblock sk.1

theorem blockPeriodicTilePattern_def (Φblock : S → G₂ → Matrix Mbar Mbar ℂ) :
    blockPeriodicTilePattern (K := K) Φblock = fun sk ↦ Φblock sk.1 := by
  rfl

@[simp]
theorem blockPeriodicTilePattern_apply (Φblock : S → G₂ → Matrix Mbar Mbar ℂ)
    (s : S) (k : K) :
    blockPeriodicTilePattern Φblock (s, k) = Φblock s := by
  rfl

/-- Periodic pilot assignment $\bar{\mathbf{x}}_{(s,k)} = \mathbf{x}_k$ repeated across all
blocks $s \in \mathcal{S}$. -/
def blockPeriodicPilot (Xmat : Matrix K K ℂ) : S × K → K → ℂ :=
  fun sk ↦ Xmat sk.2

theorem blockPeriodicPilot_def (Xmat : Matrix K K ℂ) :
    blockPeriodicPilot (S := S) Xmat = fun sk ↦ Xmat sk.2 := by
  rfl

@[simp]
theorem blockPeriodicPilot_apply (Xmat : Matrix K K ℂ) (s : S) (k : K) :
    blockPeriodicPilot Xmat (s, k) = Xmat k := by
  rfl

/-- Unit-modulus entries on the base pilot matrix $\mathbf{X}$ lift to `IsUnitModulusPilot`. -/
theorem blockPeriodic_isUnitModulusPilot {Xmat : Matrix K K ℂ}
    (hx : ∀ k₁ k₂, ‖Xmat k₁ k₂‖ = 1) :
    IsUnitModulusPilot (blockPeriodicPilot (S := S) Xmat) := by
  rw [isUnitModulusPilot_iff]
  intro ⟨s, k₁⟩ k₂
  exact hx k₁ k₂

/-- Unitary tile blocks on each block pattern $\mathbf{\Phi}_s$ lift to
`IsUnitaryTileSequence`. -/
theorem blockPeriodic_isUnitaryTileSequence [Fintype Mbar] [DecidableEq Mbar]
    {Φblock : S → G₂ → Matrix Mbar Mbar ℂ}
    (hΦ : ∀ s i, (Φblock s i)ᴴ * Φblock s i = 1) :
    IsUnitaryTileSequence (blockPeriodicTilePattern (K := K) Φblock) := by
  rw [isUnitaryTileSequence_iff]
  intro ⟨s, k⟩ i
  exact hΦ s i

private theorem blockPeriodic_entry [DecidableEq N]
    (Φblock : S → G₂ → Matrix Mbar Mbar ℂ) (Xmat : Matrix K K ℂ)
    (s : S) (k : K) (n : N) (ia : G₂ × (Mbar × Mbar)) (k₁ : K) (n₁ : N) :
    stackedSensingMatrix (N := N) (blockPeriodicTilePattern Φblock)
      (blockPeriodicPilot Xmat) ((s, k), n) (ia, (k₁, n₁)) =
    tilePatternVec (Φblock s) ia * Xmat k k₁ * if n = n₁ then 1 else 0 := by
  rw [stackedSensingMatrix_apply, slotSensingMatrix_apply]
  rfl

/-- Gram matrix factorization under block-periodic training and orthogonal pilots
$\mathbf{X}^H \mathbf{X} = K \mathbf{I}_K$:
$\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}} =
K (\mathbf{\Phi}^H \mathbf{\Phi}) \otimes \mathbf{I}_{NK}$. -/
theorem blockPeriodic_gram_eq [Fintype N] [Fintype K] [Fintype S]
    [DecidableEq N] [DecidableEq K]
    (Φblock : S → G₂ → Matrix Mbar Mbar ℂ) (Xmat : Matrix K K ℂ)
    (hX : Xmatᴴ * Xmat = (Fintype.card K : ℂ) • (1 : Matrix K K ℂ)) :
    ((stackedSensingMatrix (N := N) (blockPeriodicTilePattern Φblock)
        (blockPeriodicPilot Xmat))ᴴ *
      stackedSensingMatrix (N := N) (blockPeriodicTilePattern Φblock)
        (blockPeriodicPilot Xmat)).submatrix
      (Equiv.prodAssoc (G₂ × (Mbar × Mbar)) K N)
      (Equiv.prodAssoc (G₂ × (Mbar × Mbar)) K N) =
    (Fintype.card K : ℂ) •
      ((((Matrix.of fun s ia ↦ tilePatternVec (Φblock s) ia)ᴴ *
          Matrix.of fun s ia ↦ tilePatternVec (Φblock s) ia) ⊗ₖ
          (1 : Matrix K K ℂ)) ⊗ₖ
        (1 : Matrix N N ℂ)) := by
  let Φmat : Matrix S (G₂ × (Mbar × Mbar)) ℂ := Matrix.of fun s ia ↦ tilePatternVec (Φblock s) ia
  have hkron :
      ((stackedSensingMatrix (N := N) (blockPeriodicTilePattern Φblock)
          (blockPeriodicPilot Xmat))ᴴ *
        stackedSensingMatrix (N := N) (blockPeriodicTilePattern Φblock)
          (blockPeriodicPilot Xmat)).submatrix
        (Equiv.prodAssoc (G₂ × (Mbar × Mbar)) K N)
        (Equiv.prodAssoc (G₂ × (Mbar × Mbar)) K N) =
      ((Φmatᴴ * Φmat) ⊗ₖ (Xmatᴴ * Xmat)) ⊗ₖ (1 : Matrix N N ℂ) := by
    ext ⟨⟨ia₁, k₁⟩, n₁⟩ ⟨⟨ia₂, k₂⟩, n₂⟩
    simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.kronecker_apply, Matrix.of_apply, Φmat]
    rw [Fintype.sum_prod_type]
    have hsum_s : ∀ s : S,
        ∑ k : K, ∑ n : N,
          star (stackedSensingMatrix (N := N) (blockPeriodicTilePattern Φblock)
              (blockPeriodicPilot Xmat) ((s, k), n) (ia₁, (k₁, n₁))) *
            stackedSensingMatrix (N := N) (blockPeriodicTilePattern Φblock)
              (blockPeriodicPilot Xmat) ((s, k), n) (ia₂, (k₂, n₂)) =
        (star (tilePatternVec (Φblock s) ia₁) * tilePatternVec (Φblock s) ia₂) *
          (∑ k : K, star (Xmat k k₁) * Xmat k k₂) *
          (1 : Matrix N N ℂ) n₁ n₂ := by
      intro s
      have hn : ∀ k : K,
          ∑ n : N,
            star (stackedSensingMatrix (N := N) (blockPeriodicTilePattern Φblock)
                (blockPeriodicPilot Xmat) ((s, k), n) (ia₁, (k₁, n₁))) *
              stackedSensingMatrix (N := N) (blockPeriodicTilePattern Φblock)
                (blockPeriodicPilot Xmat) ((s, k), n) (ia₂, (k₂, n₂)) =
          (star (tilePatternVec (Φblock s) ia₁) * tilePatternVec (Φblock s) ia₂) *
            (star (Xmat k k₁) * Xmat k k₂) * (1 : Matrix N N ℂ) n₁ n₂ := by
        intro k
        by_cases hn12 : n₁ = n₂
        · subst hn12
          have hite : ∀ n : N,
              star (stackedSensingMatrix (N := N) (blockPeriodicTilePattern Φblock)
                  (blockPeriodicPilot Xmat) ((s, k), n) (ia₁, (k₁, n₁))) *
                stackedSensingMatrix (N := N) (blockPeriodicTilePattern Φblock)
                  (blockPeriodicPilot Xmat) ((s, k), n) (ia₂, (k₂, n₁)) =
              if n = n₁ then
                (star (tilePatternVec (Φblock s) ia₁) * tilePatternVec (Φblock s) ia₂) *
                  (star (Xmat k k₁) * Xmat k k₂)
              else 0 := by
            intro n
            simp only [blockPeriodic_entry]
            by_cases hnn₁ : n = n₁
            · subst hnn₁
              simp only [ite_true, mul_one, star_mul']
              ring
            · simp only [hnn₁, ite_false, mul_zero, star_zero]
          simp_rw [hite]
          simp
        · have hite : ∀ n : N,
              star (stackedSensingMatrix (N := N) (blockPeriodicTilePattern Φblock)
                  (blockPeriodicPilot Xmat) ((s, k), n) (ia₁, (k₁, n₁))) *
                stackedSensingMatrix (N := N) (blockPeriodicTilePattern Φblock)
                  (blockPeriodicPilot Xmat) ((s, k), n) (ia₂, (k₂, n₂)) =
              0 := by
            intro n
            simp only [blockPeriodic_entry]
            by_cases hnn₁ : n = n₁
            · subst hnn₁
              simp only [hn12, ite_false, mul_zero]
            · simp only [hnn₁, ite_false, mul_zero, star_zero, zero_mul]
          simp only [hite, Finset.sum_const_zero]
          simp [hn12]
      calc
        ∑ k : K, ∑ n : N,
            star (stackedSensingMatrix (N := N) (blockPeriodicTilePattern Φblock)
                (blockPeriodicPilot Xmat) ((s, k), n) (ia₁, (k₁, n₁))) *
              stackedSensingMatrix (N := N) (blockPeriodicTilePattern Φblock)
                (blockPeriodicPilot Xmat) ((s, k), n) (ia₂, (k₂, n₂))
          = ∑ k : K, (star (tilePatternVec (Φblock s) ia₁) * tilePatternVec (Φblock s) ia₂) *
              (star (Xmat k k₁) * Xmat k k₂) * (1 : Matrix N N ℂ) n₁ n₂ :=
              Finset.sum_congr rfl fun k _ ↦ hn k
        _ = (star (tilePatternVec (Φblock s) ia₁) * tilePatternVec (Φblock s) ia₂) *
              (∑ k : K, star (Xmat k k₁) * Xmat k k₂) *
              (1 : Matrix N N ℂ) n₁ n₂ := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    calc
      ∑ s : S, ∑ k : K, ∑ n : N,
          star (stackedSensingMatrix (N := N) (blockPeriodicTilePattern Φblock)
              (blockPeriodicPilot Xmat) ((s, k), n) (ia₁, (k₁, n₁))) *
            stackedSensingMatrix (N := N) (blockPeriodicTilePattern Φblock)
              (blockPeriodicPilot Xmat) ((s, k), n) (ia₂, (k₂, n₂))
        = ∑ s : S, (star (tilePatternVec (Φblock s) ia₁) * tilePatternVec (Φblock s) ia₂) *
            (∑ k : K, star (Xmat k k₁) * Xmat k k₂) *
            (1 : Matrix N N ℂ) n₁ n₂ :=
            Finset.sum_congr rfl fun s _ ↦ hsum_s s
      _ = (∑ s : S, star (tilePatternVec (Φblock s) ia₁) * tilePatternVec (Φblock s) ia₂) *
            (∑ k : K, star (Xmat k k₁) * Xmat k k₂) *
            (1 : Matrix N N ℂ) n₁ n₂ := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
  rw [hkron, hX, Matrix.kronecker_smul, Matrix.smul_kronecker]

/-- When both $\mathbf{X}^H \mathbf{X} = K \mathbf{I}_K$ and
$\mathbf{\Phi}^H \mathbf{\Phi} = \bar{M} G_2 \mathbf{I}_{\bar{M}^2 G_2}$, the full stacked
sensing Gram matrix satisfies
$\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}} = K \bar{M} G_2 \mathbf{I}_{NK\bar{M}^2 G_2}$.
-/
theorem blockPeriodic_gram_eq_scaled_one [Fintype N] [Fintype K] [Fintype Mbar] [Fintype G₂]
    [Fintype S] [DecidableEq N] [DecidableEq K] [DecidableEq Mbar] [DecidableEq G₂]
    (Φblock : S → G₂ → Matrix Mbar Mbar ℂ) (Xmat : Matrix K K ℂ)
    (hX : Xmatᴴ * Xmat = (Fintype.card K : ℂ) • (1 : Matrix K K ℂ))
    (hΦ : (Matrix.of fun s ia ↦ tilePatternVec (Φblock s) ia)ᴴ *
        (Matrix.of fun s ia ↦ tilePatternVec (Φblock s) ia) =
      ((Fintype.card Mbar * Fintype.card G₂ : ℕ) : ℂ) •
        (1 : Matrix (G₂ × (Mbar × Mbar)) (G₂ × (Mbar × Mbar)) ℂ)) :
    (stackedSensingMatrix (N := N) (blockPeriodicTilePattern Φblock)
        (blockPeriodicPilot Xmat))ᴴ *
      stackedSensingMatrix (N := N) (blockPeriodicTilePattern Φblock)
        (blockPeriodicPilot Xmat) =
    (((Fintype.card K * Fintype.card Mbar * Fintype.card G₂ : ℕ) : ℝ) : ℂ) •
      (1 : Matrix ((G₂ × (Mbar × Mbar)) × (K × N)) ((G₂ × (Mbar × Mbar)) × (K × N)) ℂ) := by
  have hsub := blockPeriodic_gram_eq (N := N) Φblock Xmat hX
  rw [hΦ, Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.one_kronecker_one,
    Matrix.one_kronecker_one, smul_smul] at hsub
  ext c₁ c₂
  have h1 := congr_fun (congr_fun hsub ((Equiv.prodAssoc _ _ _).symm c₁))
    ((Equiv.prodAssoc _ _ _).symm c₂)
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul] at h1
  rw [h1]
  by_cases hc : c₁ = c₂
  · subst hc
    simp only [ite_true, mul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    push_cast
    ring
  · have hneq : (Equiv.prodAssoc (G₂ × (Mbar × Mbar)) K N).symm c₁ ≠
        (Equiv.prodAssoc (G₂ × (Mbar × Mbar)) K N).symm c₂ :=
      (Equiv.injective _).ne hc
    simp only [hc, hneq, ite_false, mul_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]

end BlockPeriodicTraining

section LemmaTwo

variable {Mbar G₂ S : Type*}

/-- Extracts the $i$-th tile block $\mathbf{\Phi}_{s,i} \in \mathbb{C}^{\bar{M} \times \bar{M}}$
from row $s$ of a Kronecker-structured pattern matrix
$\mathbf{\Phi} \in \mathbb{C}^{(S \times \bar{M}^2) \times (G_2 \times \bar{M}^2)}$. -/
def kroneckerRowTileBlock (Φ : Matrix (S × (Mbar × Mbar)) (G₂ × (Mbar × Mbar)) ℂ)
    (sm : S × (Mbar × Mbar)) (i : G₂) : Matrix Mbar Mbar ℂ :=
  Matrix.unvecCol fun ab ↦ Φ sm (i, ab)

theorem kroneckerRowTileBlock_def (Φ : Matrix (S × (Mbar × Mbar)) (G₂ × (Mbar × Mbar)) ℂ)
    (sm : S × (Mbar × Mbar)) (i : G₂) :
    kroneckerRowTileBlock Φ sm i = Matrix.unvecCol fun ab ↦ Φ sm (i, ab) := by
  rfl

@[simp] theorem kroneckerRowTileBlock_apply
    (Φ : Matrix (S × (Mbar × Mbar)) (G₂ × (Mbar × Mbar)) ℂ)
    (sm : S × (Mbar × Mbar)) (i : G₂) (a b : Mbar) :
    kroneckerRowTileBlock Φ sm i a b = Φ sm (i, (b, a)) := by
  rfl

/-- Stacking `kroneckerRowTileBlock` across all tiles $i \in \mathcal{G}_2$ recovers row `sm`
of $\mathbf{\Phi}$. -/
theorem tilePatternVec_kroneckerRowTileBlock
    (Φ : Matrix (S × (Mbar × Mbar)) (G₂ × (Mbar × Mbar)) ℂ) (sm : S × (Mbar × Mbar)) :
    tilePatternVec (kroneckerRowTileBlock Φ sm) = Φ sm := by
  ext ⟨i, ⟨b, a⟩⟩; rw [tilePatternVec_apply]; rfl

/-- **Lemma 2**: Given $\mathbf{A} \in \mathbb{C}^{G_2 \times G_2}$ with
$\mathbf{A}^H \mathbf{A} = G_2 \mathbf{I}_{G_2}$ and $|[\mathbf{A}]_{i',i}| = 1$, and
$\breve{\mathbf{\Phi}} \in \mathbb{C}^{\bar{M}^2 \times \bar{M}^2}$ with
$\breve{\mathbf{\Phi}}^H \breve{\mathbf{\Phi}} = \bar{M} \mathbf{I}_{\bar{M}^2}$ and every row
unvectorizing to a unitary $\bar{M} \times \bar{M}$ matrix, the Kronecker product
$\mathbf{\Phi} = \mathbf{A} \otimes \breve{\mathbf{\Phi}}$ satisfies both
$\mathbf{\Phi}^H \mathbf{\Phi} = G_2 \bar{M} \mathbf{I}_{G_2 \bar{M}^2}$ and intra-tile
unitarity $\mathbf{\Phi}_{(i',m),i}^H \mathbf{\Phi}_{(i',m),i} = \mathbf{I}_{\bar{M}}$ for
every row $(i', m)$ and tile $i$. -/
theorem lemma2_kronecker_decoupling [Fintype Mbar] [Fintype G₂]
    [DecidableEq Mbar] [DecidableEq G₂]
    {A : Matrix G₂ G₂ ℂ} {Φbreve : Matrix (Mbar × Mbar) (Mbar × Mbar) ℂ}
    (hA_orth : Aᴴ * A = (Fintype.card G₂ : ℂ) • (1 : Matrix G₂ G₂ ℂ))
    (hA_mod : ∀ i' i, ‖A i' i‖ = 1)
    (hΦ_orth : Φbreveᴴ * Φbreve =
      (Fintype.card Mbar : ℂ) • (1 : Matrix (Mbar × Mbar) (Mbar × Mbar) ℂ))
    (hΦ_unit : ∀ m : Mbar × Mbar,
      (Matrix.unvecCol (Φbreve m))ᴴ * Matrix.unvecCol (Φbreve m) = 1) :
    (A ⊗ₖ Φbreve)ᴴ * (A ⊗ₖ Φbreve) =
      ((Fintype.card Mbar * Fintype.card G₂ : ℕ) : ℂ) •
        (1 : Matrix (G₂ × (Mbar × Mbar)) (G₂ × (Mbar × Mbar)) ℂ) ∧
    ∀ (i' : G₂) (m : Mbar × Mbar) (i : G₂),
      kroneckerRowTileBlock (A ⊗ₖ Φbreve) (i', m) i = A i' i • Matrix.unvecCol (Φbreve m) ∧
      (kroneckerRowTileBlock (A ⊗ₖ Φbreve) (i', m) i)ᴴ *
        kroneckerRowTileBlock (A ⊗ₖ Φbreve) (i', m) i = 1 := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA_orth, hΦ_orth,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]
    congr 1; push_cast; ring
  · intro i' m i
    have hblock :
        kroneckerRowTileBlock (A ⊗ₖ Φbreve) (i', m) i =
          A i' i • Matrix.unvecCol (Φbreve m) := by
      ext a b; simp
    refine ⟨hblock, ?_⟩
    rw [hblock, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hΦ_unit m,
      smul_smul, Complex.star_def, Complex.conj_mul', hA_mod i' i]
    simp

end LemmaTwo

section TheoremOne

/-- Block-wise circular shift $\mathsf{circshift}(\mathbf{v}, n\bar{M})$ moving the final $n$
blocks of length $\bar{M}$ to the first $n$ positions on `Fin Mbar × Fin Mbar`. -/
def circShiftBlockVec {Mbar : ℕ} (v : Fin Mbar × Fin Mbar → ℂ) (n : Fin Mbar) :
    Fin Mbar × Fin Mbar → ℂ := fun ia ↦ v (ia.1 - n, ia.2)

theorem circShiftBlockVec_def {Mbar : ℕ} (v : Fin Mbar × Fin Mbar → ℂ) (n : Fin Mbar) :
    circShiftBlockVec v n = fun ia ↦ v (ia.1 - n, ia.2) := by
  rfl

@[simp] theorem circShiftBlockVec_apply {Mbar : ℕ} (v : Fin Mbar × Fin Mbar → ℂ)
    (n i a : Fin Mbar) : circShiftBlockVec v n (i, a) = v (i - n, a) := by
  rfl

/-- Base matrix $\breve{\mathbf{\Phi}} \in \mathbb{C}^{\bar{M}^2 \times \bar{M}^2}$
constructed from two scaled-unitary base matrices $\mathbf{Z}_1, \mathbf{Z}_2$ via circular
shifts:
$\breve{\bm{\phi}}_{m,n} = \mathsf{circshift}(\mathrm{vec}^T(\mathbf{Z}_1), n\bar{M}) \odot
([\mathbf{Z}_2]_{m,:} \otimes \mathbf{1}_{\bar{M}}^T)$. -/
def brevePhi {Mbar : ℕ} (Z₁ Z₂ : Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    Matrix (Fin Mbar × Fin Mbar) (Fin Mbar × Fin Mbar) ℂ :=
  Matrix.of fun mn ia ↦ circShiftBlockVec (Matrix.vec Z₁) mn.2 ia * Z₂ mn.1 ia.1

theorem brevePhi_def {Mbar : ℕ} (Z₁ Z₂ : Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    brevePhi Z₁ Z₂ =
      Matrix.of fun mn ia ↦ circShiftBlockVec (Matrix.vec Z₁) mn.2 ia * Z₂ mn.1 ia.1 := by
  rfl

@[simp] theorem brevePhi_apply {Mbar : ℕ} (Z₁ Z₂ : Matrix (Fin Mbar) (Fin Mbar) ℂ)
    (m n i a : Fin Mbar) : brevePhi Z₁ Z₂ (m, n) (i, a) = Z₁ a (i - n) * Z₂ m i := by
  rfl

/-- **Theorem 1 (Intra-row unitarity)**: Every row $\breve{\bm{\phi}}_{m,n}$ of
$\breve{\mathbf{\Phi}}$ unvectorizes to a unitary $\bar{M} \times \bar{M}$ matrix whenever
$\mathbf{Z}_1^H \mathbf{Z}_1 = \alpha_1 \mathbf{I}$,
$|[\mathbf{Z}_2]_{m,i}|^2 = \alpha_2 / \bar{M}$, and $\alpha_1 \alpha_2 = \bar{M}$. -/
theorem theorem1_intra_row_unitary {Mbar : ℕ} [NeZero Mbar]
    {Z₁ Z₂ : Matrix (Fin Mbar) (Fin Mbar) ℂ} {α₁ α₂ : ℝ}
    (hZ₁_left : Z₁ᴴ * Z₁ = (α₁ : ℂ) • (1 : Matrix (Fin Mbar) (Fin Mbar) ℂ))
    (hZ₂_mod : ∀ m i, ‖Z₂ m i‖ ^ 2 = α₂ / (Mbar : ℝ))
    (hα : α₁ * α₂ = (Mbar : ℝ)) (m n : Fin Mbar) :
    (Matrix.unvecCol (brevePhi Z₁ Z₂ (m, n)))ᴴ *
      Matrix.unvecCol (brevePhi Z₁ Z₂ (m, n)) = 1 := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.unvecCol_apply, brevePhi_apply,
    Matrix.one_apply]
  have hsum :
      ∑ a : Fin Mbar, star (Z₁ a (i - n) * Z₂ m i) * (Z₁ a (i' - n) * Z₂ m i') =
      (star (Z₂ m i) * Z₂ m i') * ((Z₁ᴴ * Z₁) (i - n) (i' - n)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul']
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
  rw [hsum, hZ₁_left, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hii' : i = i'
  · subst hii'
    have hM_ne : (Mbar : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Mbar)
    simp only [ite_true, mul_one, Complex.star_def, Complex.conj_mul']
    rw [← Complex.ofReal_pow, hZ₂_mod m i]
    exact_mod_cast (show (α₂ / (Mbar : ℝ)) * α₁ = 1 by
      rw [div_mul_eq_mul_div, mul_comm α₂ α₁, hα, div_self hM_ne])
  · have hsub_ne : i - n ≠ i' - n := fun h ↦ hii' (sub_left_inj.mp h)
    simp [hii', hsub_ne]

/-- **Theorem 1 (Complete base-matrix construction)**: Under scaled-unitary bases
$\mathbf{Z}_1, \mathbf{Z}_2$ with $|[\mathbf{Z}_2]_{m,i}|^2 = \alpha_2 / \bar{M}$ and
$\alpha_1 \alpha_2 = \bar{M}$, the circular-shift matrix $\breve{\mathbf{\Phi}}$ satisfies both
inter-row orthogonality
$\breve{\mathbf{\Phi}}^H \breve{\mathbf{\Phi}} = \breve{\mathbf{\Phi}} \breve{\mathbf{\Phi}}^H =
\bar{M} \mathbf{I}_{\bar{M}^2}$ and intra-row unitarity
$\mathrm{unvec}(\breve{\bm{\phi}}_{m,n})^H \mathrm{unvec}(\breve{\bm{\phi}}_{m,n}) =
\mathbf{I}_{\bar{M}}$. -/
theorem theorem1_base_matrix_construction {Mbar : ℕ} [NeZero Mbar]
    {Z₁ Z₂ : Matrix (Fin Mbar) (Fin Mbar) ℂ} {α₁ α₂ : ℝ}
    (hZ₁_left : Z₁ᴴ * Z₁ = (α₁ : ℂ) • (1 : Matrix (Fin Mbar) (Fin Mbar) ℂ))
    (hZ₂_right : Z₂ * Z₂ᴴ = (α₂ : ℂ) • (1 : Matrix (Fin Mbar) (Fin Mbar) ℂ))
    (hZ₂_mod : ∀ m i, ‖Z₂ m i‖ ^ 2 = α₂ / (Mbar : ℝ))
    (hα : α₁ * α₂ = (Mbar : ℝ)) :
    (brevePhi Z₁ Z₂)ᴴ * brevePhi Z₁ Z₂ =
      (Mbar : ℂ) • (1 : Matrix (Fin Mbar × Fin Mbar) (Fin Mbar × Fin Mbar) ℂ) ∧
    brevePhi Z₁ Z₂ * (brevePhi Z₁ Z₂)ᴴ =
      (Mbar : ℂ) • (1 : Matrix (Fin Mbar × Fin Mbar) (Fin Mbar × Fin Mbar) ℂ) ∧
    ∀ mn : Fin Mbar × Fin Mbar,
      (Matrix.unvecCol (brevePhi Z₁ Z₂ mn))ᴴ * Matrix.unvecCol (brevePhi Z₁ Z₂ mn) = 1 := by
  have hM_ne : (Mbar : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Mbar)
  have hright : brevePhi Z₁ Z₂ * (brevePhi Z₁ Z₂)ᴴ =
      (Mbar : ℂ) • (1 : Matrix (Fin Mbar × Fin Mbar) (Fin Mbar × Fin Mbar) ℂ) := by
    ext ⟨m, n⟩ ⟨m', n'⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin Mbar,
        ∑ a : Fin Mbar, brevePhi Z₁ Z₂ (m, n) (i, a) * star (brevePhi Z₁ Z₂ (m', n') (i, a)) =
        star ((Z₁ᴴ * Z₁) (i - n) (i - n')) * (Z₂ m i * star (Z₂ m' i)) := by
      intro i
      simp only [brevePhi_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul',
        star_sum, star_star]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
    simp_rw [hinner, hZ₁_left, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hnn' : n = n'
    · subst hnn'
      have hα₁_conj : star (α₁ : ℂ) = (α₁ : ℂ) := Complex.conj_ofReal α₁
      simp only [ite_true, mul_one, hα₁_conj, ← Finset.mul_sum]
      have hZ₂_sum : ∑ i : Fin Mbar, Z₂ m i * star (Z₂ m' i) = (Z₂ * Z₂ᴴ) m m' := by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hZ₂_sum, hZ₂_right, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hmm' : m = m'
      · subst hmm'; simp [← Complex.ofReal_mul, hα]
      · simp [hmm']
    · have hsub_ne : ∀ i : Fin Mbar, i - n ≠ i - n' := fun i h ↦ hnn' (sub_right_inj.mp h)
      simp [hnn', hsub_ne]
  have hleft : (brevePhi Z₁ Z₂)ᴴ * brevePhi Z₁ Z₂ =
      (Mbar : ℂ) • (1 : Matrix (Fin Mbar × Fin Mbar) (Fin Mbar × Fin Mbar) ℂ) := by
    let U : Matrix (Fin Mbar × Fin Mbar) (Fin Mbar × Fin Mbar) ℂ :=
      ((Mbar : ℂ)⁻¹) • (brevePhi Z₁ Z₂)ᴴ
    have hmulR : brevePhi Z₁ Z₂ * U = 1 := by
      dsimp [U]; rw [Matrix.mul_smul, hright, smul_smul, inv_mul_cancel₀ hM_ne, one_smul]
    have hmulL : U * brevePhi Z₁ Z₂ = 1 := mul_eq_one_comm.mp hmulR
    dsimp [U] at hmulL; rw [Matrix.smul_mul] at hmulL
    calc
      (brevePhi Z₁ Z₂)ᴴ * brevePhi Z₁ Z₂
        = (Mbar : ℂ) • (((Mbar : ℂ)⁻¹) • ((brevePhi Z₁ Z₂)ᴴ * brevePhi Z₁ Z₂)) := by
            rw [smul_smul, mul_inv_cancel₀ hM_ne, one_smul]
      _ = (Mbar : ℂ) • (1 : Matrix (Fin Mbar × Fin Mbar) (Fin Mbar × Fin Mbar) ℂ) := by
            rw [hmulL]
  exact ⟨hleft, hright, fun ⟨m, n⟩ ↦
    theorem1_intra_row_unitary hZ₁_left hZ₂_mod hα m n⟩

end TheoremOne

section DftAndHadamardDesigns

/-- $d \times d$ Discrete Fourier Transform (DFT) matrix
$[\mathbf{F}_d]_{a,b} = \exp(-j 2\pi a b / d)$, defined as $\sqrt{d}$ times Mathlib's normalized
DFT matrix `Matrix.dftMatrix d`. -/
noncomputable def dftMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  (Real.sqrt d : ℂ) • Matrix.dftMatrix d

theorem dftMatrix_def (d : ℕ) :
    dftMatrix d = (Real.sqrt d : ℂ) • Matrix.dftMatrix d := by
  rfl

@[simp] theorem dftMatrix_apply (d : ℕ) (a b : Fin d) :
    dftMatrix d a b =
      Complex.exp (-2 * Real.pi * Complex.I * ((a.val * b.val : ℕ) : ℂ) / (d : ℂ)) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (Nat.ne_zero_of_lt a.isLt)
  have hsq : (Real.sqrt d : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
  rw [dftMatrix_def, Matrix.smul_apply, smul_eq_mul, Matrix.dftMatrix_apply, ← mul_assoc,
    mul_inv_cancel₀ hsq, one_mul]
  congr 2
  push_cast
  ring

/-- Every entry of the DFT matrix has unit modulus $|[\mathbf{F}_d]_{a,b}| = 1$. -/
theorem dftMatrix_norm_entry (d : ℕ) (a b : Fin d) : ‖dftMatrix d a b‖ = 1 := by
  rw [dftMatrix_apply]
  have harg : -2 * Real.pi * Complex.I * ((a.val * b.val : ℕ) : ℂ) / (d : ℂ) =
      (((-2 * Real.pi * ((a.val * b.val : ℕ) : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg]; exact Complex.norm_exp_ofReal_mul_I _

/-- Column orthogonality of the DFT matrix: $\mathbf{F}_d^H \mathbf{F}_d = d \mathbf{I}_d$. -/
theorem dftMatrix_conjTranspose_mul_self (d : ℕ) [NeZero d] :
    (dftMatrix d)ᴴ * dftMatrix d = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [dftMatrix_def, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.dftMatrix_conjTranspose_mul_self d, Complex.star_def, Complex.conj_ofReal, smul_smul]
  have hsq : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg d)
  rw [hsq]

private theorem scaled_unitary_mul_conjTranspose {d : ℕ} [NeZero d]
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    U * Uᴴ = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  let V : Matrix (Fin d) (Fin d) ℂ := ((d : ℂ)⁻¹) • Uᴴ
  have hmulL : V * U = 1 := by
    dsimp [V]; rw [Matrix.smul_mul, hU, smul_smul, inv_mul_cancel₀ hd_ne, one_smul]
  have hmulR : U * V = 1 := mul_eq_one_comm.mp hmulL
  dsimp [V] at hmulR; rw [Matrix.mul_smul] at hmulR
  calc
    U * Uᴴ = (d : ℂ) • (((d : ℂ)⁻¹) • (U * Uᴴ)) := by
      rw [smul_smul, mul_inv_cancel₀ hd_ne, one_smul]
    _ = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by rw [hmulR]

/-- Row orthogonality of the DFT matrix: $\mathbf{F}_d \mathbf{F}_d^H = d \mathbf{I}_d$. -/
theorem dftMatrix_mul_conjTranspose (d : ℕ) [NeZero d] :
    dftMatrix d * (dftMatrix d)ᴴ = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) :=
  scaled_unitary_mul_conjTranspose (dftMatrix_conjTranspose_mul_self d)

/-- Predicate asserting that a tile-pattern sequence $\bar{\mathbf{\Phi}}$ and pilot sequence
$\bar{\mathbf{x}}$ satisfy unit-modulus pilots, intra-tile unitarity, scaled-identity Gram
matrix $\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}} = K \bar{M} G_2 \mathbf{I}$,
positive definiteness, and minimum MSE trace
$\mathrm{tr}((\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}})^{-1}) = N\bar{M}$. -/
def AchievesMinLsMseDesign (N K Mbar G₂ : ℕ)
    (Φtile : (Fin G₂ × (Fin Mbar × Fin Mbar)) × Fin K → Fin G₂ →
      Matrix (Fin Mbar) (Fin Mbar) ℂ)
    (xbar : (Fin G₂ × (Fin Mbar × Fin Mbar)) × Fin K → Fin K → ℂ) : Prop :=
  let Φhat := stackedSensingMatrix (N := Fin N) Φtile xbar
  IsUnitModulusPilot xbar ∧
    IsUnitaryTileSequence Φtile ∧
    Φhatᴴ * Φhat =
      (((K * Mbar * G₂ : ℕ) : ℝ) : ℂ) •
        (1 : Matrix ((Fin G₂ × (Fin Mbar × Fin Mbar)) × (Fin K × Fin N))
          ((Fin G₂ × (Fin Mbar × Fin Mbar)) × (Fin K × Fin N)) ℂ) ∧
    (Φhatᴴ * Φhat).PosDef ∧
    (Matrix.trace (Φhatᴴ * Φhat)⁻¹).re = ((N * Mbar : ℕ) : ℝ)

theorem achievesMinLsMseDesign_iff (N K Mbar G₂ : ℕ)
    (Φtile : (Fin G₂ × (Fin Mbar × Fin Mbar)) × Fin K → Fin G₂ →
      Matrix (Fin Mbar) (Fin Mbar) ℂ)
    (xbar : (Fin G₂ × (Fin Mbar × Fin Mbar)) × Fin K → Fin K → ℂ) :
    AchievesMinLsMseDesign N K Mbar G₂ Φtile xbar ↔
      let Φhat := stackedSensingMatrix (N := Fin N) Φtile xbar
      IsUnitModulusPilot xbar ∧
        IsUnitaryTileSequence Φtile ∧
        Φhatᴴ * Φhat =
          (((K * Mbar * G₂ : ℕ) : ℝ) : ℂ) •
            (1 : Matrix ((Fin G₂ × (Fin Mbar × Fin Mbar)) × (Fin K × Fin N))
              ((Fin G₂ × (Fin Mbar × Fin Mbar)) × (Fin K × Fin N)) ℂ) ∧
        (Φhatᴴ * Φhat).PosDef ∧
        (Matrix.trace (Φhatᴴ * Φhat)⁻¹).re = ((N * Mbar : ℕ) : ℝ) :=
  Iff.rfl

/-- **General Scaled-Unitary Training Instantiation**: Any unit-modulus scaled-unitary matrices
$\mathbf{X}, \mathbf{A}, \mathbf{Z}_1, \mathbf{Z}_{2,\mathrm{base}}$ produce a block-periodic
Kronecker training schedule achieving the Lemma 1 minimum MSE bound
$\mathrm{tr}((\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}})^{-1}) = N\bar{M}$. -/
theorem scaledUnitaryTrainingDesign_achieves_min_mse (N K Mbar G₂ : ℕ)
    [NeZero N] [NeZero K] [NeZero Mbar] [NeZero G₂]
    {Xmat : Matrix (Fin K) (Fin K) ℂ} {Amat : Matrix (Fin G₂) (Fin G₂) ℂ}
    {Z₁ Z₂_base : Matrix (Fin Mbar) (Fin Mbar) ℂ}
    (hX_orth : Xmatᴴ * Xmat = (K : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ))
    (hX_mod : ∀ k₁ k₂, ‖Xmat k₁ k₂‖ = 1)
    (hA_orth : Amatᴴ * Amat = (G₂ : ℂ) • (1 : Matrix (Fin G₂) (Fin G₂) ℂ))
    (hA_mod : ∀ i' i, ‖Amat i' i‖ = 1)
    (hZ₁_orth : Z₁ᴴ * Z₁ = (Mbar : ℂ) • (1 : Matrix (Fin Mbar) (Fin Mbar) ℂ))
    (hZ₂_row : Z₂_base * Z₂_baseᴴ = (Mbar : ℂ) • (1 : Matrix (Fin Mbar) (Fin Mbar) ℂ))
    (hZ₂_mod : ∀ m i, ‖Z₂_base m i‖ = 1) :
    let Z₂ := ((Real.sqrt Mbar : ℝ)⁻¹ : ℝ) • Z₂_base
    let Φ := Amat ⊗ₖ brevePhi Z₁ Z₂
    let Φtile := blockPeriodicTilePattern (K := Fin K) fun sm ↦ kroneckerRowTileBlock Φ sm
    let xbar := blockPeriodicPilot (S := Fin G₂ × (Fin Mbar × Fin Mbar)) Xmat
    AchievesMinLsMseDesign N K Mbar G₂ Φtile xbar := by
  intro Z₂ Φ Φtile xbar
  rw [achievesMinLsMseDesign_iff]; dsimp only
  set Φhat := stackedSensingMatrix (N := Fin N) Φtile xbar
  have hM_pos : (0 : ℝ) < Mbar := Nat.cast_pos.mpr (NeZero.pos Mbar)
  have hM_ne : (Mbar : ℝ) ≠ 0 := hM_pos.ne'
  have hZ₂_right : Z₂ * Z₂ᴴ = (1 : ℂ) • (1 : Matrix (Fin Mbar) (Fin Mbar) ℂ) := by
    dsimp [Z₂]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      hZ₂_row, star_trivial, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul]
    congr 1
    exact_mod_cast (show (Real.sqrt Mbar)⁻¹ * (Real.sqrt Mbar)⁻¹ * (Mbar : ℝ) = 1 by
      rw [← mul_inv, Real.mul_self_sqrt hM_pos.le, inv_mul_cancel₀ hM_ne])
  have hZ₂_sq : ∀ m i, ‖Z₂ m i‖ ^ 2 = (1 : ℝ) / (Mbar : ℝ) := by
    intro m i; dsimp [Z₂]
    rw [norm_mul, hZ₂_mod, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg Mbar)),
      inv_pow, Real.sq_sqrt hM_pos.le, one_div]
  obtain ⟨hbreve_left, _, hbreve_unit⟩ := theorem1_base_matrix_construction
    hZ₁_orth hZ₂_right hZ₂_sq (mul_one (Mbar : ℝ))
  have hbreve_orth : (brevePhi Z₁ Z₂)ᴴ * brevePhi Z₁ Z₂ =
      (Fintype.card (Fin Mbar) : ℂ) •
        (1 : Matrix (Fin Mbar × Fin Mbar) (Fin Mbar × Fin Mbar) ℂ) := by
    simpa [Fintype.card_fin] using hbreve_left
  have hA_card : Amatᴴ * Amat =
      (Fintype.card (Fin G₂) : ℂ) • (1 : Matrix (Fin G₂) (Fin G₂) ℂ) := by
    simpa [Fintype.card_fin] using hA_orth
  obtain ⟨hΦ_orth, hΦ_tiles⟩ := lemma2_kronecker_decoupling hA_card hA_mod
    hbreve_orth hbreve_unit
  have hx_mod : IsUnitModulusPilot xbar := blockPeriodic_isUnitModulusPilot hX_mod
  have hΦ_unit : IsUnitaryTileSequence Φtile :=
    blockPeriodic_isUnitaryTileSequence fun sm i ↦ (hΦ_tiles sm.1 sm.2 i).2
  have hX_card : Xmatᴴ * Xmat =
      (Fintype.card (Fin K) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) := by
    simpa [Fintype.card_fin] using hX_orth
  have hΦ_mat : (Matrix.of fun sm ia ↦ tilePatternVec (kroneckerRowTileBlock Φ sm) ia)ᴴ *
      (Matrix.of fun sm ia ↦ tilePatternVec (kroneckerRowTileBlock Φ sm) ia) =
      ((Fintype.card (Fin Mbar) * Fintype.card (Fin G₂) : ℕ) : ℂ) •
        (1 : Matrix (Fin G₂ × (Fin Mbar × Fin Mbar)) (Fin G₂ × (Fin Mbar × Fin Mbar)) ℂ) := by
    have heq : (Matrix.of fun sm ia ↦ tilePatternVec (kroneckerRowTileBlock Φ sm) ia) = Φ := by
      ext sm ia; simp [tilePatternVec_kroneckerRowTileBlock]
    rw [heq]; exact hΦ_orth
  have hgram : Φhatᴴ * Φhat =
      (((K * Mbar * G₂ : ℕ) : ℝ) : ℂ) •
        (1 : Matrix ((Fin G₂ × (Fin Mbar × Fin Mbar)) × (Fin K × Fin N))
          ((Fin G₂ × (Fin Mbar × Fin Mbar)) × (Fin K × Fin N)) ℂ) := by
    have h1 := blockPeriodic_gram_eq_scaled_one (N := Fin N)
      (fun sm ↦ kroneckerRowTileBlock Φ sm) Xmat hX_card hΦ_mat
    simpa only [Fintype.card_fin, Nat.cast_mul] using h1
  have hgram_card : Φhatᴴ * Φhat =
      (((Fintype.card (Fin K) * Fintype.card (Fin Mbar) * Fintype.card (Fin G₂) : ℕ) : ℝ) : ℂ) •
        (1 : Matrix ((Fin G₂ × (Fin Mbar × Fin Mbar)) × (Fin K × Fin N))
          ((Fin G₂ × (Fin Mbar × Fin Mbar)) × (Fin K × Fin N)) ℂ) := by
    simpa [Fintype.card_fin] using hgram
  obtain ⟨hpos, htr, _⟩ := lemma1_mse_eq_of_scaled_unitary hgram_card
  refine ⟨hx_mod, hΦ_unit, hgram, hpos, ?_⟩
  simpa [Fintype.card_fin] using htr

/-- Explicit DFT-based tile pattern sequence
$\mathbf{\Phi} = \mathbf{F}_{G_2} \otimes \breve{\mathbf{\Phi}}(\mathbf{F}_{\bar{M}},
\bar{M}^{-1/2} \mathbf{F}_{\bar{M}})$. -/
noncomputable def dftTrainingTilePattern (K Mbar G₂ : ℕ) :
    (Fin G₂ × (Fin Mbar × Fin Mbar)) × Fin K → Fin G₂ →
      Matrix (Fin Mbar) (Fin Mbar) ℂ :=
  let Z₁ := dftMatrix Mbar
  let Z₂ := ((Real.sqrt Mbar : ℝ)⁻¹ : ℝ) • dftMatrix Mbar
  let Φ := dftMatrix G₂ ⊗ₖ brevePhi Z₁ Z₂
  blockPeriodicTilePattern fun sm ↦ kroneckerRowTileBlock Φ sm

theorem dftTrainingTilePattern_def (K Mbar G₂ : ℕ) :
    dftTrainingTilePattern K Mbar G₂ =
      let Z₁ := dftMatrix Mbar
      let Z₂ := ((Real.sqrt Mbar : ℝ)⁻¹ : ℝ) • dftMatrix Mbar
      let Φ := dftMatrix G₂ ⊗ₖ brevePhi Z₁ Z₂
      blockPeriodicTilePattern fun sm ↦ kroneckerRowTileBlock Φ sm := by
  rfl

/-- Explicit DFT-based pilot sequence $\mathbf{X} = \mathbf{F}_K$. -/
noncomputable def dftTrainingPilot (K Mbar G₂ : ℕ) :
    (Fin G₂ × (Fin Mbar × Fin Mbar)) × Fin K → Fin K → ℂ :=
  blockPeriodicPilot (dftMatrix K)

theorem dftTrainingPilot_def (K Mbar G₂ : ℕ) :
    dftTrainingPilot K Mbar G₂ = blockPeriodicPilot (dftMatrix K) := by
  rfl

/-- **DFT Instantiation Theorem**: For arbitrary positive integers $N, K, \bar{M}, G_2 \ge 1$,
the closed-form DFT training design satisfies all pilot and BD-RIS unitary constraints and
achieves the Lemma 1 minimum MSE bound
$\mathrm{tr}((\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}})^{-1}) = N\bar{M}$. -/
theorem dftTrainingDesign_achieves_min_mse (N K Mbar G₂ : ℕ)
    [NeZero N] [NeZero K] [NeZero Mbar] [NeZero G₂] :
    AchievesMinLsMseDesign N K Mbar G₂
      (dftTrainingTilePattern K Mbar G₂) (dftTrainingPilot (Mbar := Mbar) (G₂ := G₂) K) :=
  scaledUnitaryTrainingDesign_achieves_min_mse N K Mbar G₂
    (dftMatrix_conjTranspose_mul_self K) (dftMatrix_norm_entry K)
    (dftMatrix_conjTranspose_mul_self G₂) (dftMatrix_norm_entry G₂)
    (dftMatrix_conjTranspose_mul_self Mbar) (dftMatrix_mul_conjTranspose Mbar)
    (dftMatrix_norm_entry Mbar)

private theorem realHadamard_map_norm_entry {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : D.IsHadamard) (i j : Fin d) : ‖D.map Complex.ofReal i j‖ = 1 := by
  rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hD.apply_mem i j) with h | h <;> simp [h]

private theorem realHadamard_map_conjTranspose_mul {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : D.IsHadamard) :
    (D.map Complex.ofReal)ᴴ * D.map Complex.ofReal = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have heq : (D.map Complex.ofReal)ᴴ * D.map Complex.ofReal = (Dᴴ * D).map Complex.ofReal := by
    ext i j
    simp [Matrix.mul_apply]
  rw [heq, hD.conjTranspose_mul]
  ext i j
  by_cases hij : i = j <;> simp [hij]

private theorem realHadamard_map_mul_conjTranspose {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : D.IsHadamard) :
    D.map Complex.ofReal * (D.map Complex.ofReal)ᴴ = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have heq : D.map Complex.ofReal * (D.map Complex.ofReal)ᴴ = (D * Dᴴ).map Complex.ofReal := by
    ext i j
    simp [Matrix.mul_apply]
  rw [heq, hD.mul_conjTranspose]
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Concrete $1 \times 1$ real Hadamard matrix $[1]$. -/
def hadamardOne : Matrix (Fin 1) (Fin 1) ℝ := 1

theorem hadamardOne_def : hadamardOne = 1 := by rfl

theorem isHadamard_hadamardOne : hadamardOne.IsHadamard := by
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · fin_cases i; fin_cases j; simp [hadamardOne]
  · simp [hadamardOne]
  · simp [hadamardOne]

/-- Concrete $2 \times 2$ real Hadamard matrix $\begin{bmatrix} 1 & 1 \\ 1 & -1 \end{bmatrix}$. -/
def hadamardTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1

theorem hadamardTwo_def :
    hadamardTwo = Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1 := by rfl

theorem isHadamard_hadamardTwo : hadamardTwo.IsHadamard := by
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [hadamardTwo, Unitary.mem_iff_eq_one_or_eq_neg_one]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamardTwo, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamardTwo, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num

/-- Every power of two $2^k$ admits an explicit real `Matrix.IsHadamard` matrix via Sylvester's
Kronecker recursion `hadamardTwo ⊗ₖ ...`. -/
theorem exists_hadamard_pow_two (k : ℕ) :
    ∃ D : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ, D.IsHadamard := by
  induction k with
  | zero => exact ⟨hadamardOne, isHadamard_hadamardOne⟩
  | succ k ih =>
    obtain ⟨D, hD⟩ := ih
    let e : Fin (2 ^ (k + 1)) ≃ Fin (2 ^ k) × Fin 2 :=
      (finCongr (pow_succ 2 k)).trans finProdFinEquiv.symm
    exact ⟨_, (Matrix.isHadamard_submatrix_equiv_iff e e).mpr
      (hD.kronecker isHadamard_hadamardTwo)⟩

/-- **Hadamard Instantiation Theorem**: Given real Hadamard matrices $\mathbf{D}_K$,
$\mathbf{D}_{G_2}$, $\mathbf{D}_{\bar{M},1}$, and $\mathbf{D}_{\bar{M},2}$ satisfying
Mathlib's `Matrix.IsHadamard`, the closed-form Hadamard training design satisfies all pilot and
BD-RIS unitary constraints and achieves the Lemma 1 minimum MSE bound
$\mathrm{tr}((\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}})^{-1}) = N\bar{M}$. -/
theorem hadamardTrainingDesign_achieves_min_mse (N K Mbar G₂ : ℕ)
    [NeZero N] [NeZero K] [NeZero Mbar] [NeZero G₂]
    {X_H : Matrix (Fin K) (Fin K) ℝ} {A_H : Matrix (Fin G₂) (Fin G₂) ℝ}
    {Z₁_H Z₂_H : Matrix (Fin Mbar) (Fin Mbar) ℝ}
    (hX : X_H.IsHadamard) (hA : A_H.IsHadamard)
    (hZ₁ : Z₁_H.IsHadamard) (hZ₂ : Z₂_H.IsHadamard) :
    let Z₂ := ((Real.sqrt Mbar : ℝ)⁻¹ : ℝ) • Z₂_H.map Complex.ofReal
    let Φ := A_H.map Complex.ofReal ⊗ₖ brevePhi (Z₁_H.map Complex.ofReal) Z₂
    let Φtile := blockPeriodicTilePattern (K := Fin K) fun sm ↦ kroneckerRowTileBlock Φ sm
    let xbar := blockPeriodicPilot (S := Fin G₂ × (Fin Mbar × Fin Mbar))
      (X_H.map Complex.ofReal)
    AchievesMinLsMseDesign N K Mbar G₂ Φtile xbar :=
  scaledUnitaryTrainingDesign_achieves_min_mse N K Mbar G₂
    (realHadamard_map_conjTranspose_mul hX) (realHadamard_map_norm_entry hX)
    (realHadamard_map_conjTranspose_mul hA) (realHadamard_map_norm_entry hA)
    (realHadamard_map_conjTranspose_mul hZ₁) (realHadamard_map_mul_conjTranspose hZ₂)
    (realHadamard_map_norm_entry hZ₂)

/-- **Multi-User Simultaneous Orthogonal Training Extension** (Section III-D, FDMA/CDM): When $U$
users with per-user antenna counts $K_u$ transmit mutually orthogonal pilots simultaneously with
total user antenna count $K = \sum_{u \in \mathcal{U}} K_u \ge 1$, instantiating the DFT
training schedule with dimension $K$ yields total training overhead
$\sum_u K_u \bar{M}^2 G_2 = K \bar{M}^2 G_2$ and achieves the Lemma 1 minimum LS MSE bound
$\mathrm{tr}((\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}})^{-1}) = N\bar{M}$. -/
theorem multiUser_dftTrainingDesign_achieves_min_mse {User : Type*} [Fintype User]
    (K_user : User → ℕ) {N K Mbar G₂ : ℕ} [NeZero N] [NeZero K] [NeZero Mbar] [NeZero G₂]
    (hK : ∑ u : User, K_user u = K) :
    (∑ u : User, trainingOverhead (K_user u) Mbar G₂) = trainingOverhead K Mbar G₂ ∧
      AchievesMinLsMseDesign N K Mbar G₂
        (dftTrainingTilePattern K Mbar G₂) (dftTrainingPilot (Mbar := Mbar) (G₂ := G₂) K) := by
  refine ⟨?_, dftTrainingDesign_achieves_min_mse N K Mbar G₂⟩
  simp_rw [trainingOverhead_def, ← Finset.sum_mul, hK]

/-- **Multi-User Sequential TDD Orthogonal Training Extension** (Section III-D, TDD): When each
user $u \in \mathcal{U}$ with $K_u \ge 1$ antennas transmits sequentially in its own time slot
using a per-user DFT training schedule of dimension $K_u$, the summed training overhead still equals
$K \bar{M}^2 G_2$ for $K = \sum_u K_u$, and every user achieves the Lemma 1 minimum LS MSE
design bound. -/
theorem multiUser_tdd_dftTrainingDesign_achieves_min_mse {User : Type*} [Fintype User]
    (K_user : User → ℕ) {N K Mbar G₂ : ℕ}
    [NeZero N] [∀ u, NeZero (K_user u)] [NeZero Mbar] [NeZero G₂]
    (hK : ∑ u : User, K_user u = K) :
    (∑ u : User, trainingOverhead (K_user u) Mbar G₂) = trainingOverhead K Mbar G₂ ∧
      ∀ u : User, AchievesMinLsMseDesign N (K_user u) Mbar G₂
        (dftTrainingTilePattern (K_user u) Mbar G₂)
        (dftTrainingPilot (Mbar := Mbar) (G₂ := G₂) (K_user u)) := by
  refine ⟨?_, fun u ↦ dftTrainingDesign_achieves_min_mse N (K_user u) Mbar G₂⟩
  simp_rw [trainingOverhead_def, ← Finset.sum_mul, hK]

end DftAndHadamardDesigns

section MultiSectorChannelEstimation

variable {N Mbar G₁ G₂ Gbar L User : Type*}

/-- Multi-sector BD-RIS unitary constraint across $L$ sectors:
$\sum_{l \in \mathcal{L}} \tilde{\mathbf{\Phi}}_{l,g}^H \tilde{\mathbf{\Phi}}_{l,g} =
\mathbf{I}_{\bar{M}}$ for all $g \in \mathcal{G}_1$. -/
def IsMultiSectorUnitary [Fintype L] [Fintype Mbar] [DecidableEq Mbar]
    (Φtilde : L → G₁ → Matrix Mbar Mbar ℂ) : Prop :=
  ∀ g : G₁, ∑ l : L, (Φtilde l g)ᴴ * Φtilde l g = 1

theorem isMultiSectorUnitary_iff [Fintype L] [Fintype Mbar] [DecidableEq Mbar]
    (Φtilde : L → G₁ → Matrix Mbar Mbar ℂ) :
    IsMultiSectorUnitary Φtilde ↔ ∀ g : G₁, ∑ l : L, (Φtilde l g)ᴴ * Φtilde l g = 1 := Iff.rfl

/-- Per-user group-level cascaded channel
$\bar{\mathbf{Q}}_{k,g} = \mathbf{h}_{k,g}^T \otimes \mathbf{G}_g \in
\mathbb{C}^{N \times \bar{M}^2}$ for user $k$ and group $g$. -/
def multiSectorUserCascadedMatrix (G : G₁ → Matrix N Mbar ℂ)
    (h : User → G₁ → Mbar → ℂ) (k : User) (g : G₁) : Matrix N (Mbar × Mbar) ℂ :=
  Matrix.of fun n ab ↦ h k g ab.1 * G g n ab.2

theorem multiSectorUserCascadedMatrix_def (G : G₁ → Matrix N Mbar ℂ)
    (h : User → G₁ → Mbar → ℂ) (k : User) (g : G₁) :
    multiSectorUserCascadedMatrix G h k g =
      Matrix.of fun n ab ↦ h k g ab.1 * G g n ab.2 := by
  rfl

@[simp] theorem multiSectorUserCascadedMatrix_apply (G : G₁ → Matrix N Mbar ℂ)
    (h : User → G₁ → Mbar → ℂ) (k : User) (g : G₁) (n : N) (a b : Mbar) :
    multiSectorUserCascadedMatrix G h k g n (a, b) = h k g a * G g n b := by
  rfl

/-- Multi-sector uplink channel for user $k$ covered by sector $l = \mathrm{sectorOf}(k)$:
$\mathbf{h}_{\mathrm{u},k} = \sum_{g \in \mathcal{G}_1} \bar{\mathbf{Q}}_{k,g}
\mathrm{vec}(\tilde{\mathbf{\Phi}}_{l,g})$. -/
def multiSectorUplinkUserChannel [Fintype Mbar] [Fintype G₁]
    (G : G₁ → Matrix N Mbar ℂ) (Φtilde : L → G₁ → Matrix Mbar Mbar ℂ)
    (h : User → G₁ → Mbar → ℂ) (sectorOf : User → L) (k : User) : N → ℂ :=
  ∑ g : G₁, multiSectorUserCascadedMatrix G h k g *ᵥ Matrix.vec (Φtilde (sectorOf k) g)

theorem multiSectorUplinkUserChannel_def [Fintype Mbar] [Fintype G₁]
    (G : G₁ → Matrix N Mbar ℂ) (Φtilde : L → G₁ → Matrix Mbar Mbar ℂ)
    (h : User → G₁ → Mbar → ℂ) (sectorOf : User → L) (k : User) :
    multiSectorUplinkUserChannel G Φtilde h sectorOf k =
      ∑ g : G₁, multiSectorUserCascadedMatrix G h k g *ᵥ Matrix.vec (Φtilde (sectorOf k) g) := by
  rfl

/-- Combined tile-level cascaded channel
$\mathbf{Q}_{k,i} = \sum_{j=1}^{\bar{G}} \bar{\mathbf{Q}}_{k,(i,j)} \in
\mathbb{C}^{N \times \bar{M}^2}$ for user $k$ and tile $i \in \mathcal{G}_2$. -/
def multiSectorTileCascadedMatrix [Fintype Gbar]
    (Qbar : User → G₂ × Gbar → Matrix N (Mbar × Mbar) ℂ)
    (k : User) (i : G₂) : Matrix N (Mbar × Mbar) ℂ :=
  ∑ j : Gbar, Qbar k (i, j)

theorem multiSectorTileCascadedMatrix_def [Fintype Gbar]
    (Qbar : User → G₂ × Gbar → Matrix N (Mbar × Mbar) ℂ) (k : User) (i : G₂) :
    multiSectorTileCascadedMatrix Qbar k i = ∑ j : Gbar, Qbar k (i, j) := by
  rfl

/-- Successive sector-by-sector schedule activating sector $l_0$ with scattering pattern
$\tilde{\mathbf{\Phi}}_{l_0}$ while setting $\tilde{\mathbf{\Phi}}_{l'} = \mathbf{0}$ for
$l' \ne l_0$. -/
def successiveSectorScattering [DecidableEq L] (l₀ : L)
    (Φ_active : G₁ → Matrix Mbar Mbar ℂ) : L → G₁ → Matrix Mbar Mbar ℂ :=
  fun l g ↦ if l = l₀ then Φ_active g else 0

theorem successiveSectorScattering_def [DecidableEq L] (l₀ : L)
    (Φ_active : G₁ → Matrix Mbar Mbar ℂ) :
    successiveSectorScattering l₀ Φ_active = fun l g ↦ if l = l₀ then Φ_active g else 0 := by
  rfl

@[simp] theorem successiveSectorScattering_apply_self [DecidableEq L] (l₀ : L)
    (Φ_active : G₁ → Matrix Mbar Mbar ℂ) (g : G₁) :
    successiveSectorScattering l₀ Φ_active l₀ g = Φ_active g := by
  simp [successiveSectorScattering_def]

@[simp] theorem successiveSectorScattering_apply_of_ne [DecidableEq L] (l₀ : L)
    (Φ_active : G₁ → Matrix Mbar Mbar ℂ) {l : L} (hl : l ≠ l₀) (g : G₁) :
    successiveSectorScattering l₀ Φ_active l g = 0 := by
  simp [successiveSectorScattering_def, hl]

/-- Activating a single sector $l_0$ with a group-unitary pattern $\tilde{\mathbf{\Phi}}_{l_0}$
and setting $\tilde{\mathbf{\Phi}}_{l'} = \mathbf{0}$ for $l' \ne l_0$ satisfies the
multi-sector unitary constraint $\sum_{l \in \mathcal{L}} \tilde{\mathbf{\Phi}}_{l,g}^H
\tilde{\mathbf{\Phi}}_{l,g} = \mathbf{I}_{\bar{M}}$. -/
theorem successiveSectorScattering_isMultiSectorUnitary [Fintype L] [Fintype Mbar]
    [DecidableEq L] [DecidableEq Mbar]
    {l₀ : L} {Φ_active : G₁ → Matrix Mbar Mbar ℂ} (hΦ : IsGroupUnitary Φ_active) :
    IsMultiSectorUnitary (successiveSectorScattering l₀ Φ_active) := by
  rw [isMultiSectorUnitary_iff]; intro g
  have hterm : ∀ l : L,
      (successiveSectorScattering l₀ Φ_active l g)ᴴ *
        successiveSectorScattering l₀ Φ_active l g = if l = l₀ then 1 else 0 := by
    intro l; by_cases hl : l = l₀
    · subst hl; simp [(isGroupUnitary_iff Φ_active).mp hΦ g]
    · simp [hl]
  simp_rw [hterm]; simp

/-- Under the successive sector-by-sector schedule with tile-shared patterns on sector $l_0$,
the uplink channel of every user $k$ in sector $l_0$ reduces identically to the reflective
tile-based model $\mathbf{h}_{\mathrm{u},k} = \sum_{i \in \mathcal{G}_2} \mathbf{Q}_{k,i}
\mathrm{vec}(\mathbf{\Phi}_i)$. -/
theorem successiveSectorUplink_eq_tile_sum [Fintype Mbar] [Fintype G₂] [Fintype Gbar]
    [DecidableEq L] (G : G₂ × Gbar → Matrix N Mbar ℂ) (h : User → G₂ × Gbar → Mbar → ℂ)
    (sectorOf : User → L) (l₀ : L) (Φtile : G₂ → Matrix Mbar Mbar ℂ)
    {k : User} (hk : sectorOf k = l₀) :
    multiSectorUplinkUserChannel G
        (successiveSectorScattering l₀ fun ij : G₂ × Gbar ↦ Φtile ij.1) h sectorOf k =
      ∑ i : G₂,
        multiSectorTileCascadedMatrix (multiSectorUserCascadedMatrix G h) k i *ᵥ
          Matrix.vec (Φtile i) := by
  rw [multiSectorUplinkUserChannel_def, hk, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [multiSectorTileCascadedMatrix_def, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [successiveSectorScattering_apply_self]

/-- Total training overhead across $L$ sectors with per-sector user counts $K_l$ summing to
$\sum_{l \in \mathcal{L}} K_l = K$:
$T_1 = \sum_{l \in \mathcal{L}} K_l \bar{M}^2 G_2 = K \bar{M}^2 G_2$ and
$T_1 \bar{G} = K M \bar{M}$. -/
theorem multiSectorTrainingOverhead_eq [Fintype L] (K_sec : L → ℕ)
    {K M Mbar G₁ G₂ Gbar : ℕ}
    (hK : ∑ l : L, K_sec l = K) (hM : M = G₁ * Mbar) (hG : G₁ = G₂ * Gbar) :
    (∑ l : L, trainingOverhead (K_sec l) Mbar G₂) = trainingOverhead K Mbar G₂ ∧
      (∑ l : L, trainingOverhead (K_sec l) Mbar G₂) * Gbar = K * M * Mbar := by
  have hsum : (∑ l : L, trainingOverhead (K_sec l) Mbar G₂) = trainingOverhead K Mbar G₂ := by
    simp_rw [trainingOverhead_def, ← Finset.sum_mul, hK]
  exact ⟨hsum, hsum ▸ trainingOverhead_mul_tileSize hM hG⟩

/-- **Per-Sector Synthesis Theorem (Section III-E, Steps S1–S2)**: Under the successive
sector-by-sector schedule activating sector $l_0$ with the DFT training tile design, (1) total
training overhead across all $L$ sectors equals $K \bar{M}^2 G_2$ (with $T_1 \bar{G} = K M
\bar{M}$), (2) the sector-$l_0$ DFT schedule achieves `AchievesMinLsMseDesign`, (3) every
training slot satisfies `IsMultiSectorUnitary`, (4) each sector-$l_0$ user channel matches the
tile-based reflective sum, and (5) under continuous circularly symmetric complex Gaussian noise
$\mathbf{n} \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$, the LS estimator attains exact
minimum Bochner-integral MSE $\frac{\sigma^2}{P_\mathrm{u}} N \bar{M}$. -/
theorem multiSector_dftTraining_achieves_min_mse {L User Ω : Type*} [Fintype L] [DecidableEq L]
    [MeasurableSpace Ω] (K_sec : L → ℕ) {N K M Mbar G₁ G₂ Gbar : ℕ}
    [NeZero N] [∀ l, NeZero (K_sec l)] [NeZero Mbar] [NeZero G₂]
    (hK : ∑ l : L, K_sec l = K) (hM : M = G₁ * Mbar) (hG : G₁ = G₂ * Gbar)
    (G : Fin G₂ × Fin Gbar → Matrix (Fin N) (Fin Mbar) ℂ)
    (h : User → Fin G₂ × Fin Gbar → Fin Mbar → ℂ) (sectorOf : User → L) (l₀ : L)
    {P : MeasureTheory.Measure Ω} {Pu σ : ℝ} (hPu : 0 < Pu)
    (q : (Fin G₂ × (Fin Mbar × Fin Mbar)) × (Fin (K_sec l₀) × Fin N) → ℂ)
    (n : Ω → ((Fin G₂ × (Fin Mbar × Fin Mbar)) × Fin (K_sec l₀)) × Fin N → ℂ)
    (hn : ProbabilityTheory.HasLaw n
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (((σ ^ 2 : ℝ) : ℂ) •
          (1 : Matrix (((Fin G₂ × (Fin Mbar × Fin Mbar)) × Fin (K_sec l₀)) × Fin N)
            (((Fin G₂ × (Fin Mbar × Fin Mbar)) × Fin (K_sec l₀)) × Fin N) ℂ))) P) :
    let Φtile := dftTrainingTilePattern (K_sec l₀) Mbar G₂
    let xbar := dftTrainingPilot (Mbar := Mbar) (G₂ := G₂) (K_sec l₀)
    let Φhat := stackedSensingMatrix (N := Fin N) Φtile xbar
    (∑ l : L, trainingOverhead (K_sec l) Mbar G₂) = trainingOverhead K Mbar G₂ ∧
    (∑ l : L, trainingOverhead (K_sec l) Mbar G₂) * Gbar = K * M * Mbar ∧
    AchievesMinLsMseDesign N (K_sec l₀) Mbar G₂ Φtile xbar ∧
    (∀ t, IsMultiSectorUnitary
      (successiveSectorScattering l₀ fun ij : Fin G₂ × Fin Gbar ↦ Φtile t ij.1)) ∧
    (∀ (t) {k : User}, sectorOf k = l₀ →
      multiSectorUplinkUserChannel G
          (successiveSectorScattering l₀ fun ij : Fin G₂ × Fin Gbar ↦ Φtile t ij.1)
          h sectorOf k =
        ∑ i : Fin G₂,
          multiSectorTileCascadedMatrix (multiSectorUserCascadedMatrix G h) k i *ᵥ
            Matrix.vec (Φtile t i)) ∧
    ∫ ω, (star (lsChannelEstimator Pu Φhat ((Real.sqrt Pu : ℂ) • (Φhat *ᵥ q) + n ω) - q) ⬝ᵥ
        (lsChannelEstimator Pu Φhat
          ((Real.sqrt Pu : ℂ) • (Φhat *ᵥ q) + n ω) - q)).re ∂P =
      (σ ^ 2 / Pu) * ((N * Mbar : ℕ) : ℝ) := by
  intro Φtile xbar Φhat
  obtain ⟨hover1, hover2⟩ := multiSectorTrainingOverhead_eq K_sec hK hM hG
  have hmin := dftTrainingDesign_achieves_min_mse N (K_sec l₀) Mbar G₂
  obtain ⟨_, hunit, hgram, _, _⟩ :=
    (achievesMinLsMseDesign_iff N (K_sec l₀) Mbar G₂ Φtile xbar).mp hmin
  have hgroup : ∀ t, IsGroupUnitary fun ij : Fin G₂ × Fin Gbar ↦ Φtile t ij.1 := by
    intro t
    rw [isGroupUnitary_iff]
    intro ij
    exact (isUnitaryTileSequence_iff Φtile).mp hunit t ij.1
  have hgram_card : Φhatᴴ * Φhat =
      (((Fintype.card (Fin (K_sec l₀)) * Fintype.card (Fin Mbar) *
          Fintype.card (Fin G₂) : ℕ) : ℝ) : ℂ) •
        (1 : Matrix ((Fin G₂ × (Fin Mbar × Fin Mbar)) × (Fin (K_sec l₀) × Fin N))
          ((Fin G₂ × (Fin Mbar × Fin Mbar)) × (Fin (K_sec l₀) × Fin N)) ℂ) := by
    simpa [Fintype.card_fin] using hgram
  have hmse :
      ∫ ω, (star (lsChannelEstimator Pu Φhat ((Real.sqrt Pu : ℂ) • (Φhat *ᵥ q) + n ω) - q) ⬝ᵥ
          (lsChannelEstimator Pu Φhat
            ((Real.sqrt Pu : ℂ) • (Φhat *ᵥ q) + n ω) - q)).re ∂P =
        (σ ^ 2 / Pu) * ((N * Mbar : ℕ) : ℝ) := by
    simpa [Fintype.card_fin] using
      lsEstimator_mse_eq_min (N := Fin N) hPu hgram_card q n hn
  refine ⟨hover1, hover2, hmin,
    fun t ↦ successiveSectorScattering_isMultiSectorUnitary (hgroup t),
    fun t {k} hk ↦ successiveSectorUplink_eq_tile_sum G h sectorOf l₀ (Φtile t) hk, hmse⟩

/-- **Per-Sector Synthesis Theorem (Independent Slots, Section III-E, Steps S1–S2)**: Variant
of `multiSector_dftTraining_achieves_min_mse` under mutually independent per-slot continuous
circularly symmetric complex Gaussian noise
$\mathbf{n}_t \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I}_N)$, attaining the same exact
minimum Bochner-integral MSE $\frac{\sigma^2}{P_\mathrm{u}} N \bar{M}$. -/
theorem multiSector_dftTraining_achieves_min_mse_of_iIndepFun {L User Ω : Type*} [Fintype L]
    [DecidableEq L] [MeasurableSpace Ω] (K_sec : L → ℕ) {N K M Mbar G₁ G₂ Gbar : ℕ}
    [NeZero N] [∀ l, NeZero (K_sec l)] [NeZero Mbar] [NeZero G₂]
    (hK : ∑ l : L, K_sec l = K) (hM : M = G₁ * Mbar) (hG : G₁ = G₂ * Gbar)
    (G : Fin G₂ × Fin Gbar → Matrix (Fin N) (Fin Mbar) ℂ)
    (h : User → Fin G₂ × Fin Gbar → Fin Mbar → ℂ) (sectorOf : User → L) (l₀ : L)
    {P : MeasureTheory.Measure Ω} {Pu σ : ℝ} (hPu : 0 < Pu)
    (q : (Fin G₂ × (Fin Mbar × Fin Mbar)) × (Fin (K_sec l₀) × Fin N) → ℂ)
    (n : Ω → ((Fin G₂ × (Fin Mbar × Fin Mbar)) × Fin (K_sec l₀)) → Fin N → ℂ)
    (hn_law : ∀ t, ProbabilityTheory.HasLaw (fun ω ↦ n ω t)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) P)
    (hn_indep : ProbabilityTheory.iIndepFun (fun t ω ↦ n ω t) P) :
    let Φtile := dftTrainingTilePattern (K_sec l₀) Mbar G₂
    let xbar := dftTrainingPilot (Mbar := Mbar) (G₂ := G₂) (K_sec l₀)
    let Φhat := stackedSensingMatrix (N := Fin N) Φtile xbar
    (∑ l : L, trainingOverhead (K_sec l) Mbar G₂) = trainingOverhead K Mbar G₂ ∧
    (∑ l : L, trainingOverhead (K_sec l) Mbar G₂) * Gbar = K * M * Mbar ∧
    AchievesMinLsMseDesign N (K_sec l₀) Mbar G₂ Φtile xbar ∧
    (∀ t, IsMultiSectorUnitary
      (successiveSectorScattering l₀ fun ij : Fin G₂ × Fin Gbar ↦ Φtile t ij.1)) ∧
    (∀ (t) {k : User}, sectorOf k = l₀ →
      multiSectorUplinkUserChannel G
          (successiveSectorScattering l₀ fun ij : Fin G₂ × Fin Gbar ↦ Φtile t ij.1)
          h sectorOf k =
        ∑ i : Fin G₂,
          multiSectorTileCascadedMatrix (multiSectorUserCascadedMatrix G h) k i *ᵥ
            Matrix.vec (Φtile t i)) ∧
    ∫ ω, (star (lsChannelEstimator Pu Φhat
          ((Real.sqrt Pu : ℂ) • (Φhat *ᵥ q) + Function.uncurry (n ω)) - q) ⬝ᵥ
        (lsChannelEstimator Pu Φhat
          ((Real.sqrt Pu : ℂ) • (Φhat *ᵥ q) + Function.uncurry (n ω)) - q)).re ∂P =
      (σ ^ 2 / Pu) * ((N * Mbar : ℕ) : ℝ) := by
  intro Φtile xbar Φhat
  obtain ⟨hover1, hover2⟩ := multiSectorTrainingOverhead_eq K_sec hK hM hG
  have hmin := dftTrainingDesign_achieves_min_mse N (K_sec l₀) Mbar G₂
  obtain ⟨_, hunit, hgram, _, _⟩ :=
    (achievesMinLsMseDesign_iff N (K_sec l₀) Mbar G₂ Φtile xbar).mp hmin
  have hgroup : ∀ t, IsGroupUnitary fun ij : Fin G₂ × Fin Gbar ↦ Φtile t ij.1 := by
    intro t
    rw [isGroupUnitary_iff]
    intro ij
    exact (isUnitaryTileSequence_iff Φtile).mp hunit t ij.1
  have hgram_card : Φhatᴴ * Φhat =
      (((Fintype.card (Fin (K_sec l₀)) * Fintype.card (Fin Mbar) *
          Fintype.card (Fin G₂) : ℕ) : ℝ) : ℂ) •
        (1 : Matrix ((Fin G₂ × (Fin Mbar × Fin Mbar)) × (Fin (K_sec l₀) × Fin N))
          ((Fin G₂ × (Fin Mbar × Fin Mbar)) × (Fin (K_sec l₀) × Fin N)) ℂ) := by
    simpa [Fintype.card_fin] using hgram
  have hmse :
      ∫ ω, (star (lsChannelEstimator Pu Φhat
            ((Real.sqrt Pu : ℂ) • (Φhat *ᵥ q) + Function.uncurry (n ω)) - q) ⬝ᵥ
          (lsChannelEstimator Pu Φhat
            ((Real.sqrt Pu : ℂ) • (Φhat *ᵥ q) + Function.uncurry (n ω)) - q)).re ∂P =
        (σ ^ 2 / Pu) * ((N * Mbar : ℕ) : ℝ) := by
    simpa [Fintype.card_fin] using
      lsEstimator_mse_eq_min_of_iIndepFun (N := Fin N) hPu hgram_card q n hn_law hn_indep
  refine ⟨hover1, hover2, hmin,
    fun t ↦ successiveSectorScattering_isMultiSectorUnitary (hgroup t),
    fun t {k} hk ↦ successiveSectorUplink_eq_tile_sum G h sectorOf l₀ (Φtile t) hk, hmse⟩

end MultiSectorChannelEstimation

end Papers.arxiv_2403_18087
