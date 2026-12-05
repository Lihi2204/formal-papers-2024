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

public import Papers.arxiv_2404_09050.WaveStability

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Intended-Domain Non-Vacuity and Source Discrepancy Witnesses

Joint intended-domain non-vacuity witness on a conforming curved two-block `P = 2` (`m = 3`)
Gauss–Lobatto–Legendre (GLL) mesh (`twoBlockCurvedDomain`), together with formal counterexamples
and verified repairs for the two statement discrepancies in `arXiv:2404.09050v1`:

1. **Joint intended-domain non-vacuity and repaired projection (`repairedDirichletL`)**:
   - `twoBlockCurvedDomain` is conforming (`twoBlockCurvedDomain_conforming`).
   - Selecting the 5 distinct north boundary nodes `![2, 5, 8, 11, 14]` yields a full-row-rank
     matrix `repairedDirichletL` (`repairedDirichletL_injective`) satisfying
     `ker repairedDirichletL ⊆ ker e_{∂Ω₁}` (`repairedDirichletL_ker_bdry1`), positive definite
     weighted Gram matrix (`twoBlockCurved_weightedGram_posDef`), Green's first identity
     (`twoBlockCurved_lemma1`), Dirac sampling (`twoBlockCurved_diracSource_sampling`), and a
     nonzero global ODE wave trajectory with antitone energy (`twoBlockCurved_wave_antitone`).
2. **Erratum 1 (`eqs. 42–43`, `report.tex:454–461`)**:
   - For every conforming `TwoBlockDomain`, `bdry1Extract` duplicates the north interface corner
     row (`bdry1Extract_northCorner_eq`), fails full row rank
     (`not_injective_bdry1Extract_transpose_mulVec`), makes `weightedGram H D.bdry1Extract`
     singular for every `H` (`weightedGram_bdry1Extract_det_eq_zero`), and causes
     `bdry1Extract * sbpProjection H_Ω bdry1Extract ≠ 0` on `twoBlockCurvedDomain`
     (`bdry1Extract_mul_sbpProjection_ne_zero`).
3. **Erratum 2 (`Lemma 4.1`, `eq. 47`, `report.tex:471–492`)**:
   - `erratum2_unscaledEnergy_counterexample`: on `twoBlockCurvedDomain` at wave speed `c = 2`, a
     consistent Dirichlet-satisfying wave trajectory has strictly positive derivative of
     `paperUnscaledWaveEnergy` at `t = 0` and strictly increasing unscaled energy for `t > 0`,
     refuting both the equality and `≤ 0` monotonicity in `eq. (47)`.
   - `erratum2_boundaryDissipation_counterexample`: even with `v(0) = 0` (so the missing `c²`
     term has zero derivative at `t = 0`), a non-Dirichlet boundary velocity on `∂Ω₃` at `c = 2`
     yields dissipation `-4 ‖e_{∂Ω₃} P v'(0)‖_{H_{∂Ω₃}}² ≠ -2 ‖e_{∂Ω₃} P v'(0)‖_{H_{∂Ω₃}}²`,
     refuting the omitted `c` factor in `eq. (47)`.

## Main declarations

- `Papers.arxiv_2404_09050`: `twoBlockCurvedDomain`, `twoBlockCurvedDomain_conforming`,
  `repairedDirichletCols`, `repairedDirichletL`, `repairedDirichletL_injective`,
  `repairedDirichletL_ker_bdry1`, `twoBlockCurved_weightedGram_posDef`, `twoBlockCurved_lemma1`,
  `twoBlockCurved_diracSource_sampling`, `twoBlockCurved_wave_antitone`,
  `bdry1Extract_northCorner_eq`, `not_injective_bdry1Extract_transpose_mulVec`,
  `weightedGram_bdry1Extract_det_eq_zero`, `bdry1Extract_mul_sbpProjection_ne_zero`,
  `paperUnscaledWaveEnergy`, `erratum2_unscaledEnergy_counterexample`,
  `erratum2_boundaryDissipation_counterexample`.

## Source correspondence

- `report.tex` (`arXiv:2404.09050v1`):
  eqs. `(42)–(43)`, Lemma 4.1, and eq. `(47)`.
-/

@[expose] public section

namespace Papers.arxiv_2404_09050

open scoped Matrix Polynomial
open NumericalAnalysis.SummationByParts
open PaperLib.NumericalAnalysis.SummationByParts

/-! ### 1. Curved Two-Block GLL Benchmark and Repaired Dirichlet Constraint -/

/-- Non-affine curved two-block `P = 2` (`m = 3`, `Nhat = 15`) GLL benchmark `TwoBlockDomain`. -/
noncomputable def twoBlockCurvedDomain : TwoBlockDomain 3 15 where
  left :=
    { D₁ := gllDiffMatrix 2
      ω := NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights 2
      x := twoBlockCurvedX0
      y := twoBlockCurvedY }
  right :=
    { D₁ := gllDiffMatrix 2
      ω := NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights 2
      x := twoBlockCurvedX1
      y := twoBlockCurvedY }
  φ := twoBlockPhi

theorem twoBlockCurvedDomain_def : twoBlockCurvedDomain = {
    left :=
      { D₁ := gllDiffMatrix 2
        ω := NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights 2
        x := twoBlockCurvedX0, y := twoBlockCurvedY }
    right :=
      { D₁ := gllDiffMatrix 2
        ω := NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights 2
        x := twoBlockCurvedX1, y := twoBlockCurvedY }
    φ := twoBlockPhi } := rfl

/-- Conformity proof for `twoBlockCurvedDomain`. -/
theorem twoBlockCurvedDomain_conforming : IsTwoBlockConforming twoBlockCurvedDomain := by
  have hC := twoBlockCurvedGrid_conforming
  refine ⟨by decide, rfl, rfl,
    (isPaperFirstDerivSBP_iff_isFirstDerivSBP (by decide) _ _).mpr (hC.hsbp 0),
    hC.hω 0, hC.hJ 0, hC.hJ 1, twoBlockPhi_surjective,
    twoBlockCurved_interface_coords.1, twoBlockCurved_interface_coords.2, fun _ j ↦ ?_⟩
  fin_cases j <;> rfl

/-- The 5 distinct deduplicated north-boundary (`∂Ω₁`) global indices on `twoBlockCurvedDomain`.
-/
def repairedDirichletCols : Fin 5 → Fin 15 := ![2, 5, 8, 11, 14]

theorem repairedDirichletCols_def : repairedDirichletCols = ![2, 5, 8, 11, 14] := rfl

/-- Full-row-rank Dirichlet constraint matrix `L ∈ ℝ^{5 × 15}` removing the duplicate north
interface corner row on `twoBlockCurvedDomain`. -/
def repairedDirichletL : Matrix (Fin 5) (Fin 15) ℝ :=
  rowSelectionMatrix repairedDirichletCols

theorem repairedDirichletL_def :
    repairedDirichletL = rowSelectionMatrix repairedDirichletCols := rfl

/-- Full row rank (`Injective Lᵀ.mulVec`) of `repairedDirichletL`. -/
theorem repairedDirichletL_injective : Function.Injective repairedDirichletLᵀ.mulVec := by
  refine injective_transpose_mulVec_of_rowInjective ?_ fun _ _ ↦ rfl
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [repairedDirichletCols]

private lemma repairedDirichletL_mulVec_single {q : Fin 15}
    (hq : ∀ k : Fin 5, repairedDirichletCols k ≠ q) :
    repairedDirichletL *ᵥ Pi.single q (1 : ℝ) = 0 := by
  ext k; rw [Matrix.mulVec, dotProduct, Pi.zero_apply, Finset.sum_eq_single q]
  · simp [repairedDirichletL_def, rowSelectionMatrix_apply, hq k]
  · intro j _ hj; simp [hj]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma faceExtract_mul_blockRestr {m : ℕ} (hm : 0 < m) (b : Fin 2) (f : BlockFace)
    (i : Fin m) (p : Fin (m * m + m * m)) :
    (f.extract m * blockRestr (twoBlockPairEquiv m) b) i p =
      if twoBlockPairEquiv m ⟨b, match f with
        | .west => (⟨0, hm⟩, i)
        | .east => (⟨m - 1, Nat.sub_lt hm one_pos⟩, i)
        | .south => (i, ⟨0, hm⟩)
        | .north => (i, ⟨m - 1, Nat.sub_lt hm one_pos⟩)⟩ = p then 1 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  cases f
  · rw [Finset.sum_eq_single ⟨0, hm⟩]
    · rw [Finset.sum_eq_single i]
      · simp [BlockFace.extract_apply, blockRestr_apply]
      · intro l _ hl; simp [BlockFace.extract_apply, hl.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro a _ ha; exact Finset.sum_eq_zero fun l _ ↦ by
        simp [BlockFace.extract_apply, Fin.val_ne_of_ne ha]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [Finset.sum_eq_single ⟨m - 1, Nat.sub_lt hm one_pos⟩]
    · rw [Finset.sum_eq_single i]
      · simp [BlockFace.extract_apply, blockRestr_apply]
      · intro l _ hl; simp [BlockFace.extract_apply, hl.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro a _ ha; exact Finset.sum_eq_zero fun l _ ↦ by
        simp [BlockFace.extract_apply, Fin.val_ne_of_ne ha]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single ⟨0, hm⟩]
      · simp [BlockFace.extract_apply, blockRestr_apply]
      · intro l _ hl; simp [BlockFace.extract_apply, Fin.val_ne_of_ne hl]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro a _ ha; exact Finset.sum_eq_zero fun l _ ↦ by
        simp [BlockFace.extract_apply, ha.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single ⟨m - 1, Nat.sub_lt hm one_pos⟩]
      · simp [BlockFace.extract_apply, blockRestr_apply]
      · intro l _ hl; simp [BlockFace.extract_apply, Fin.val_ne_of_ne hl]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro a _ ha; exact Finset.sum_eq_zero fun l _ ↦ by
        simp [BlockFace.extract_apply, ha.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma liftedFaceExtract_E_apply {m Nhat : ℕ} (hm : 0 < m)
    (D : TwoBlockDomain m Nhat) (b : Fin 2) (f : BlockFace) (i : Fin m) (q : Fin Nhat) :
    (liftedFaceExtract (twoBlockPairEquiv m) (b, f) * D.toMultiBlockGrid.E) i q =
      if D.φ (twoBlockPairEquiv m ⟨b, match f with
        | .west => (⟨0, hm⟩, i)
        | .east => (⟨m - 1, Nat.sub_lt hm one_pos⟩, i)
        | .south => (i, ⟨0, hm⟩)
        | .north => (i, ⟨m - 1, Nat.sub_lt hm one_pos⟩)⟩) = q then 1 else 0 := by
  rw [TwoBlockDomain.toMultiBlockGrid_def, Matrix.mul_apply, liftedFaceExtract_def,
    MultiBlockGrid.E_def]
  change ∑ p : Fin (m * m + m * m),
      (f.extract m * blockRestr (twoBlockPairEquiv m) b) i p * embeddingMatrix D.φ p q = _
  simp_rw [faceExtract_mul_blockRestr hm b f i]
  rw [Finset.sum_eq_single (twoBlockPairEquiv m ⟨b, match f with
      | .west => (⟨0, hm⟩, i)
      | .east => (⟨m - 1, Nat.sub_lt hm one_pos⟩, i)
      | .south => (i, ⟨0, hm⟩)
      | .north => (i, ⟨m - 1, Nat.sub_lt hm one_pos⟩)⟩)]
  · simp [embeddingMatrix_apply]
  · intro p _ hp; simp [hp.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma finSumFinEquiv_symm_castAdd_wit {m : ℕ} (x : Fin m) :
    finSumFinEquiv.symm (Fin.castAdd m x) = Sum.inl x :=
  (finSumFinEquiv.symm_apply_eq).mpr rfl

private lemma finSumFinEquiv_symm_natAdd_wit {m : ℕ} (x : Fin m) :
    finSumFinEquiv.symm (Fin.natAdd m x) = Sum.inr x :=
  (finSumFinEquiv.symm_apply_eq).mpr rfl

private lemma bdry1Extract_castAdd {m Nhat : ℕ} (hm : 0 < m) (D : TwoBlockDomain m Nhat)
    (i : Fin m) (q : Fin Nhat) :
    D.bdry1Extract (Fin.castAdd m i) q =
      if D.φ (twoBlockPairEquiv m ⟨0, (i, ⟨m - 1, Nat.sub_lt hm one_pos⟩)⟩) = q then 1 else 0 := by
  rw [TwoBlockDomain.bdry1Extract_def, TwoBlockDomain.stackRows_def, Matrix.of_apply,
    finSumFinEquiv_symm_castAdd_wit, Sum.elim_inl]
  exact liftedFaceExtract_E_apply hm D 0 .north i q

private lemma bdry1Extract_natAdd {m Nhat : ℕ} (hm : 0 < m) (D : TwoBlockDomain m Nhat)
    (i : Fin m) (q : Fin Nhat) :
    D.bdry1Extract (Fin.natAdd m i) q =
      if D.φ (twoBlockPairEquiv m ⟨1, (i, ⟨m - 1, Nat.sub_lt hm one_pos⟩)⟩) = q then 1 else 0 := by
  rw [TwoBlockDomain.bdry1Extract_def, TwoBlockDomain.stackRows_def, Matrix.of_apply,
    finSumFinEquiv_symm_natAdd_wit, Sum.elim_inr]
  exact liftedFaceExtract_E_apply hm D 1 .north i q

private lemma bdry3Extract_castAdd {m Nhat : ℕ} (hm : 0 < m) (D : TwoBlockDomain m Nhat)
    (j : Fin m) (q : Fin Nhat) :
    D.bdry3Extract (Fin.castAdd m j) q =
      if D.φ (twoBlockPairEquiv m ⟨0, (⟨0, hm⟩, j)⟩) = q then 1 else 0 := by
  rw [TwoBlockDomain.bdry3Extract_def, TwoBlockDomain.stackRows_def, Matrix.of_apply,
    finSumFinEquiv_symm_castAdd_wit, Sum.elim_inl]
  exact liftedFaceExtract_E_apply hm D 0 .west j q

private lemma bdry3Extract_natAdd {m Nhat : ℕ} (hm : 0 < m) (D : TwoBlockDomain m Nhat)
    (j : Fin m) (q : Fin Nhat) :
    D.bdry3Extract (Fin.natAdd m j) q =
      if D.φ (twoBlockPairEquiv m ⟨1, (⟨m - 1, Nat.sub_lt hm one_pos⟩, j)⟩) = q then 1 else 0 := by
  rw [TwoBlockDomain.bdry3Extract_def, TwoBlockDomain.stackRows_def, Matrix.of_apply,
    finSumFinEquiv_symm_natAdd_wit, Sum.elim_inr]
  exact liftedFaceExtract_E_apply hm D 1 .east j q

/-- Kernel inclusion `ker repairedDirichletL ⊆ ker twoBlockCurvedDomain.bdry1Extract`. -/
theorem repairedDirichletL_ker_bdry1 (w : Fin 15 → ℝ)
    (hw : repairedDirichletL *ᵥ w = 0) :
    twoBlockCurvedDomain.bdry1Extract *ᵥ w = 0 := by
  have hc : ∀ k : Fin 5, w (repairedDirichletCols k) = 0 := fun k ↦ by
    have hk := congr_fun hw k
    simp only [repairedDirichletL, rowSelectionMatrix_apply, Matrix.mulVec, dotProduct,
      Pi.zero_apply] at hk
    rw [Finset.sum_eq_single (repairedDirichletCols k)] at hk
    · simpa using hk
    · intro j _ hj; simp [eq_comm, hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  ext r
  have hm : 0 < 3 := by decide
  change (twoBlockCurvedDomain.bdry1Extract *ᵥ w) r = 0
  rw [Matrix.mulVec, dotProduct]
  cases hrs : finSumFinEquiv.symm r with
  | inl i =>
    rw [finSumFinEquiv.symm_apply_eq.mp hrs, finSumFinEquiv_apply_left]
    simp_rw [bdry1Extract_castAdd hm twoBlockCurvedDomain i]
    set q := twoBlockCurvedDomain.φ (twoBlockPairEquiv 3 ⟨0, (i, ⟨3 - 1, Nat.sub_lt hm one_pos⟩)⟩)
    rw [Finset.sum_eq_single q]
    · simp only [↓reduceIte, one_mul]
      fin_cases i <;> [exact hc 0; exact hc 1; exact hc 2]
    · intro p _ hp; simp [hp.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | inr i =>
    rw [finSumFinEquiv.symm_apply_eq.mp hrs, finSumFinEquiv_apply_right]
    simp_rw [bdry1Extract_natAdd hm twoBlockCurvedDomain i]
    set q := twoBlockCurvedDomain.φ (twoBlockPairEquiv 3 ⟨1, (i, ⟨3 - 1, Nat.sub_lt hm one_pos⟩)⟩)
    rw [Finset.sum_eq_single q]
    · simp only [↓reduceIte, one_mul]
      fin_cases i <;> [exact hc 2; exact hc 3; exact hc 4]
    · intro p _ hp; simp [hp.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Positive definiteness of the weighted Gram matrix `L H_Ω⁻¹ Lᵀ` for `repairedDirichletL` on
`twoBlockCurvedDomain`. -/
theorem twoBlockCurved_weightedGram_posDef :
    (weightedGram twoBlockCurvedDomain.toMultiBlockGrid.reducedVolumeNorm
      repairedDirichletL).PosDef :=
  posDef_weightedGram
    (twoBlockCurvedDomain.toMultiBlockGrid.reducedVolumeNorm_posDef
      (twoBlockCurvedDomain.toMultiBlockGrid_conforming twoBlockCurvedDomain_conforming))
    repairedDirichletL_injective

/-- Instantiation of Lemma 3.1 on the curved two-block GLL domain `twoBlockCurvedDomain`. -/
theorem twoBlockCurved_lemma1 (u v : Fin 15 → ℝ) :
    let G := twoBlockCurvedDomain.toMultiBlockGrid
    sbpInner G.reducedVolumeNorm u (twoBlockCurvedDomain.oneSidedReducedLaplacian *ᵥ v) =
      -sbpInner G.volumeNormPlus (G.physDxPlus *ᵥ (G.E *ᵥ u)) (G.physDxPlus *ᵥ (G.E *ᵥ v)) -
        sbpInner G.volumeNormPlus (G.physDyPlus *ᵥ (G.E *ᵥ u)) (G.physDyPlus *ᵥ (G.E *ᵥ v)) +
        (sbpInner twoBlockCurvedDomain.bdry1Norm (twoBlockCurvedDomain.bdry1Extract *ᵥ u)
            (twoBlockCurvedDomain.bdry1NormalDeriv *ᵥ v) +
          sbpInner twoBlockCurvedDomain.bdry2Norm (twoBlockCurvedDomain.bdry2Extract *ᵥ u)
            (twoBlockCurvedDomain.bdry2NormalDeriv *ᵥ v) +
          sbpInner twoBlockCurvedDomain.bdry3Norm (twoBlockCurvedDomain.bdry3Extract *ᵥ u)
            (twoBlockCurvedDomain.bdry3NormalDeriv *ᵥ v)) :=
  twoBlockCurvedDomain.twoBlock_lemma1 twoBlockCurvedDomain_conforming u v

/-- Instantiation of Dirac point-source sampling `(u, d_s)_{H_Ω} = u i_s` on
`twoBlockCurvedDomain`. -/
theorem twoBlockCurved_diracSource_sampling (i_s : Fin 15) (u : Fin 15 → ℝ) :
    sbpInner twoBlockCurvedDomain.toMultiBlockGrid.reducedVolumeNorm u
      (diracSource twoBlockCurvedDomain i_s) = u i_s :=
  sbpInner_diracSource twoBlockCurvedDomain_conforming i_s u

section WaveODE

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private noncomputable def waveCompanion {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 1 A B

private noncomputable def waveFlowV {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (v₀ v'₀ : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun i ↦ (NormedSpace.exp (t • waveCompanion A B) *ᵥ Sum.elim v₀ v'₀) (Sum.inl i)

private noncomputable def waveFlowV' {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (v₀ v'₀ : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun i ↦ (NormedSpace.exp (t • waveCompanion A B) *ᵥ Sum.elim v₀ v'₀) (Sum.inr i)

private lemma waveFlow_zero {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (v₀ v'₀ : Fin n → ℝ) :
    waveFlowV A B v₀ v'₀ 0 = v₀ ∧ waveFlowV' A B v₀ v'₀ 0 = v'₀ := by
  constructor <;>
  · ext i; simp only [waveFlowV, waveFlowV', zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec,
      Sum.elim_inl, Sum.elim_inr]

private lemma waveFlow_hasDerivAt {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (v₀ v'₀ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (waveFlowV A B v₀ v'₀) (waveFlowV' A B v₀ v'₀ t) t ∧
      HasDerivAt (waveFlowV' A B v₀ v'₀)
        (A *ᵥ waveFlowV A B v₀ v'₀ t + B *ᵥ waveFlowV' A B v₀ v'₀ t) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • waveCompanion A B))
      (waveCompanion A B * NormedSpace.exp (t • waveCompanion A B)) t :=
    hasDerivAt_exp_smul_const' (waveCompanion A B) t
  have hvec : HasDerivAt
      (fun s : ℝ ↦ NormedSpace.exp (s • waveCompanion A B) *ᵥ Sum.elim v₀ v'₀)
      ((waveCompanion A B * NormedSpace.exp (t • waveCompanion A B)) *ᵥ Sum.elim v₀ v'₀) t := by
    rw [hasDerivAt_pi]; intro x; simp only [Matrix.mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun y _ ↦
      ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp hexp) x)) y).mul_const _
  have hZ : (waveCompanion A B * NormedSpace.exp (t • waveCompanion A B)) *ᵥ Sum.elim v₀ v'₀ =
      Sum.elim (waveFlowV' A B v₀ v'₀ t)
        (A *ᵥ waveFlowV A B v₀ v'₀ t + B *ᵥ waveFlowV' A B v₀ v'₀ t) := by
    rw [← Matrix.mulVec_mulVec, waveCompanion, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]
    ext x; cases x <;> rfl
  rw [hZ, hasDerivAt_pi] at hvec
  exact ⟨hasDerivAt_pi.mpr fun i ↦ hvec (Sum.inl i), hasDerivAt_pi.mpr fun i ↦ hvec (Sum.inr i)⟩

end WaveODE

/-- Joint intended-domain non-vacuity witness for repaired Lemma 4.1 (`paperWave_energy_antitone`):
on `twoBlockCurvedDomain` at wave speed `c = 2` with `repairedDirichletL`, there exists a
nonzero homogeneous wave trajectory satisfying the Dirichlet constraint and non-increasing
repaired energy everywhere on `ℝ`. -/
theorem twoBlockCurved_wave_antitone :
    ∃ v v' : ℝ → (Fin 15 → ℝ),
      v 0 ≠ 0 ∧ repairedDirichletL *ᵥ v 0 = 0 ∧ repairedDirichletL *ᵥ v' 0 = 0 ∧
      (∀ t : ℝ, HasDerivAt v (v' t) t ∧
        HasDerivAt v' (paperWaveA twoBlockCurvedDomain 2 repairedDirichletL *ᵥ v t +
          paperWaveB twoBlockCurvedDomain 2 repairedDirichletL *ᵥ v' t) t) ∧
      AntitoneOn
        (fun t ↦ paperWaveEnergy twoBlockCurvedDomain 2 repairedDirichletL (v t) (v' t))
        Set.univ := by
  let A := paperWaveA twoBlockCurvedDomain 2 repairedDirichletL
  let B := paperWaveB twoBlockCurvedDomain 2 repairedDirichletL
  let v₀ : Fin 15 → ℝ := Pi.single 4 1
  let v'₀ : Fin 15 → ℝ := 0
  have hv0_ker : repairedDirichletL *ᵥ v₀ = 0 :=
    repairedDirichletL_mulVec_single fun k ↦ by fin_cases k <;> decide
  refine ⟨waveFlowV A B v₀ v'₀, waveFlowV' A B v₀ v'₀, ?_, ?_, ?_,
    waveFlow_hasDerivAt A B v₀ v'₀, ?_⟩
  · rw [(waveFlow_zero A B v₀ v'₀).1]
    intro hz; have h4 := congr_fun hz 4; simp [v₀] at h4
  · rw [(waveFlow_zero A B v₀ v'₀).1]; exact hv0_ker
  · rw [(waveFlow_zero A B v₀ v'₀).2, Matrix.mulVec_zero]
  · exact paperWave_energy_antitone twoBlockCurvedDomain_conforming (by norm_num)
      repairedDirichletL_injective repairedDirichletL_ker_bdry1 convex_univ
      (fun t _ ↦ (waveFlow_hasDerivAt A B v₀ v'₀ t).1)
      (fun t _ ↦ (waveFlow_hasDerivAt A B v₀ v'₀ t).2)

/-! ### 2. Erratum 1: Singular Gram Matrix for `L = e_{∂Ω₁}` (eqs. 42–43) -/

/-- For every conforming `TwoBlockDomain`, the north boundary trace `D.bdry1Extract` assigns
identical rows to the east-north corner of block `0` and the west-north corner of block `1`. -/
theorem bdry1Extract_northCorner_eq {m Nhat : ℕ} {D : TwoBlockDomain m Nhat}
    (hD : IsTwoBlockConforming D) (q : Fin Nhat) :
    let hm0 : 0 < m := by have := hD.1; omega
    D.bdry1Extract (Fin.castAdd m ⟨m - 1, Nat.sub_lt hm0 one_pos⟩) q =
      D.bdry1Extract (Fin.natAdd m ⟨0, hm0⟩) q := by
  intro hm0
  rw [bdry1Extract_castAdd hm0 D _ q, bdry1Extract_natAdd hm0 D _ q]
  rw [hD.2.2.2.2.2.2.2.2.2.2 hm0 ⟨m - 1, Nat.sub_lt hm0 one_pos⟩]

/-- Erratum 1 counterexample (full row rank): for every conforming `TwoBlockDomain`, setting
`L = e_{∂Ω₁}` (`D.bdry1Extract`) fails full row rank (`Function.Injective Lᵀ.mulVec`). -/
theorem not_injective_bdry1Extract_transpose_mulVec {m Nhat : ℕ} {D : TwoBlockDomain m Nhat}
    (hD : IsTwoBlockConforming D) : ¬ Function.Injective D.bdry1Extractᵀ.mulVec := by
  intro hinj
  have hm0 : 0 < m := by have := hD.1; omega
  let r₁ : Fin (m + m) := Fin.castAdd m ⟨m - 1, Nat.sub_lt hm0 one_pos⟩
  let r₂ : Fin (m + m) := Fin.natAdd m ⟨0, hm0⟩
  have hne : r₁ ≠ r₂ := by simp [r₁, r₂, Fin.ext_iff]; omega
  let z : Fin (m + m) → ℝ := fun r ↦ if r = r₁ then 1 else if r = r₂ then -1 else 0
  have hz : D.bdry1Extractᵀ *ᵥ z = D.bdry1Extractᵀ *ᵥ (0 : Fin (m + m) → ℝ) := by
    ext q; rw [Matrix.mulVec_zero, Pi.zero_apply, Matrix.mulVec, dotProduct]
    have hsum : ∑ r : Fin (m + m), D.bdry1Extractᵀ q r * z r =
        D.bdry1Extractᵀ q r₁ * z r₁ + D.bdry1Extractᵀ q r₂ * z r₂ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₁)]
      have hr2 : r₂ ∈ Finset.univ.erase r₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hr2]
      have hrest : ∑ r ∈ (Finset.univ.erase r₁).erase r₂, D.bdry1Extractᵀ q r * z r = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have hr' := Finset.mem_erase.mp hr
          have hr'' := Finset.mem_erase.mp hr'.2
          simp [z, hr'.1, hr''.1]
      rw [hrest, add_zero]
    rw [hsum]
    simp only [Matrix.transpose_apply, z, ↓reduceIte, hne.symm, mul_one, mul_neg]
    rw [bdry1Extract_northCorner_eq hD q]; ring
  have hz0 := congr_fun (hinj hz) r₁
  simp [z] at hz0

/-- Erratum 1 counterexample (singular weighted Gram matrix): for every conforming `TwoBlockDomain`
and every weight matrix `H`, `(weightedGram H D.bdry1Extract).det = 0`. -/
theorem weightedGram_bdry1Extract_det_eq_zero {m Nhat : ℕ} {D : TwoBlockDomain m Nhat}
    (hD : IsTwoBlockConforming D) (H : Matrix (Fin Nhat) (Fin Nhat) ℝ) :
    (weightedGram H D.bdry1Extract).det = 0 := by
  have hm0 : 0 < m := by have := hD.1; omega
  let r₁ : Fin (m + m) := Fin.castAdd m ⟨m - 1, Nat.sub_lt hm0 one_pos⟩
  let r₂ : Fin (m + m) := Fin.natAdd m ⟨0, hm0⟩
  have hne : r₁ ≠ r₂ := by simp [r₁, r₂, Fin.ext_iff]; omega
  refine Matrix.det_zero_of_row_eq hne (funext fun k ↦ ?_)
  simp only [weightedGram_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bdry1Extract_northCorner_eq hD i]

/-- Erratum 1 counterexample on `twoBlockCurvedDomain`: using the paper's `L = e_{∂Ω₁}` yields a
singular weighted Gram matrix whose totalized projection fails the Dirichlet constraint `L P = 0`.
-/
theorem bdry1Extract_mul_sbpProjection_ne_zero :
    twoBlockCurvedDomain.bdry1Extract *
      sbpProjection twoBlockCurvedDomain.toMultiBlockGrid.reducedVolumeNorm
        twoBlockCurvedDomain.bdry1Extract ≠ 0 := by
  have hdet := weightedGram_bdry1Extract_det_eq_zero twoBlockCurvedDomain_conforming
    twoBlockCurvedDomain.toMultiBlockGrid.reducedVolumeNorm
  have hinv : (weightedGram twoBlockCurvedDomain.toMultiBlockGrid.reducedVolumeNorm
      twoBlockCurvedDomain.bdry1Extract)⁻¹ = 0 :=
    Matrix.nonsing_inv_apply_not_isUnit _ (by simp [hdet])
  have hP : sbpProjection twoBlockCurvedDomain.toMultiBlockGrid.reducedVolumeNorm
      twoBlockCurvedDomain.bdry1Extract = 1 := by
    rw [sbpProjection_def, hinv]; simp
  rw [hP, Matrix.mul_one]
  intro hz
  have h02 := congr_fun (congr_fun hz (Fin.castAdd 3 0)) (2 : Fin 15)
  rw [bdry1Extract_castAdd (by decide) twoBlockCurvedDomain 0 2, Matrix.zero_apply] at h02
  rw [show (⟨3 - 1, Nat.sub_lt (by decide) one_pos⟩ : Fin 3) = 2 from rfl] at h02
  have hq : twoBlockCurvedDomain.φ (twoBlockPairEquiv 3 ⟨0, (0, 2)⟩) = 2 := rfl
  rw [hq] at h02; norm_num at h02

/-! ### 3. Erratum 2: Omitted `c²` and `c` Factors in Lemma 4.1 / eq. (47) -/

/-- Unscaled energy functional appearing verbatim on the LHS of `eq. (47)` in `arXiv:2404.09050v1`
(omitting the `c²` factors on the spatial gradient norms):
`‖u'‖_{H_Ω}² + ‖D_x⁺ E P u‖_{H_Ω⁺}² + ‖D_y⁺ E P u‖_{H_Ω⁺}²`. -/
noncomputable def paperUnscaledWaveEnergy {m Nhat r : ℕ} (D : TwoBlockDomain m Nhat)
    (L : Matrix (Fin r) (Fin Nhat) ℝ) (u u' : Fin Nhat → ℝ) : ℝ :=
  let G := D.toMultiBlockGrid
  let P := sbpProjection G.reducedVolumeNorm L
  sbpNormSq G.reducedVolumeNorm u' +
    sbpNormSq G.volumeNormPlus (G.physDxPlus *ᵥ (G.E *ᵥ (P *ᵥ u))) +
    sbpNormSq G.volumeNormPlus (G.physDyPlus *ᵥ (G.E *ᵥ (P *ᵥ u)))

theorem paperUnscaledWaveEnergy_def {m Nhat r : ℕ} (D : TwoBlockDomain m Nhat)
    (L : Matrix (Fin r) (Fin Nhat) ℝ) (u u' : Fin Nhat → ℝ) :
    paperUnscaledWaveEnergy D L u u' =
      sbpNormSq D.toMultiBlockGrid.reducedVolumeNorm u' +
        sbpNormSq D.toMultiBlockGrid.volumeNormPlus
          (D.toMultiBlockGrid.physDxPlus *ᵥ (D.toMultiBlockGrid.E *ᵥ
            (sbpProjection D.toMultiBlockGrid.reducedVolumeNorm L *ᵥ u))) +
        sbpNormSq D.toMultiBlockGrid.volumeNormPlus
          (D.toMultiBlockGrid.physDyPlus *ᵥ (D.toMultiBlockGrid.E *ᵥ
            (sbpProjection D.toMultiBlockGrid.reducedVolumeNorm L *ᵥ u))) := rfl

private lemma hasDerivAt_mulVec_local {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ)
    {f : ℝ → (Fin l → ℝ)} {f' : Fin l → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ M *ᵥ f s) (M *ᵥ f') t := by
  rw [hasDerivAt_pi] at hf ⊢; intro i; simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ ↦ (hf j).const_mul (M i j)

private lemma hasDerivAt_quad_local {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.IsSymm)
    {u : ℝ → (Fin k → ℝ)} {u' : Fin k → ℝ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ (S *ᵥ u s)) (2 * (u' ⬝ᵥ (S *ᵥ u t))) t := by
  have hu' := hasDerivAt_mulVec_local S hu
  have hdot : HasDerivAt (fun s ↦ u s ⬝ᵥ (S *ᵥ u s))
      (∑ i : Fin k, (u' i * (S *ᵥ u t) i + u t i * (S *ᵥ u') i)) t := by
    rw [hasDerivAt_pi] at hu hu'
    exact HasDerivAt.fun_sum fun i _ ↦ (hu i).mul (hu' i)
  have hsym : u t ⬝ᵥ (S *ᵥ u') = u' ⬝ᵥ (S *ᵥ u t) := by
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← hS.eq, Matrix.vecMul_transpose, dotProduct_comm]
  have hsum : ∑ i : Fin k, (u' i * (S *ᵥ u t) i + u t i * (S *ᵥ u') i) =
      2 * (u' ⬝ᵥ (S *ᵥ u t)) := by
    rw [Finset.sum_add_distrib]; change u' ⬝ᵥ (S *ᵥ u t) + u t ⬝ᵥ (S *ᵥ u') = _; rw [hsym]; ring
  rwa [hsum] at hdot

private lemma unscaledEnergy_hasDerivAt_zero (v₀ v'₀ : Fin 15 → ℝ) :
    let D := twoBlockCurvedDomain
    let G := D.toMultiBlockGrid
    let P := sbpProjection G.reducedVolumeNorm repairedDirichletL
    let A := paperWaveA D 2 repairedDirichletL
    let B := paperWaveB D 2 repairedDirichletL
    HasDerivAt (fun s ↦ paperUnscaledWaveEnergy D repairedDirichletL
        (waveFlowV A B v₀ v'₀ s) (waveFlowV' A B v₀ v'₀ s))
      (-2 * 2 * sbpNormSq D.bdry3Norm (D.bdry3Extract *ᵥ (P *ᵥ v'₀)) +
        2 * (1 - (2 : ℝ) ^ 2) *
          (sbpInner G.volumeNormPlus (G.physDxPlus *ᵥ (G.E *ᵥ (P *ᵥ v'₀)))
              (G.physDxPlus *ᵥ (G.E *ᵥ (P *ᵥ v₀))) +
            sbpInner G.volumeNormPlus (G.physDyPlus *ᵥ (G.E *ᵥ (P *ᵥ v'₀)))
              (G.physDyPlus *ᵥ (G.E *ᵥ (P *ᵥ v₀))))) 0 := by
  intro D G P A B
  obtain ⟨hv, hv'⟩ := waveFlow_hasDerivAt A B v₀ v'₀ 0
  have hE := paperWave_hasDerivAt_energy twoBlockCurvedDomain_conforming
    repairedDirichletL_injective repairedDirichletL_ker_bdry1 hv hv'
  have hG := D.toMultiBlockGrid_conforming twoBlockCurvedDomain_conforming
  have hHP : G.volumeNormPlus.IsSymm := by
    simpa [Matrix.IsSymm] using (G.volumeNormPlus_posDef hG).isHermitian.eq
  have hdx := hasDerivAt_quad_local hHP (hasDerivAt_mulVec_local (G.physDxPlus * G.E * P) hv)
  have hdy := hasDerivAt_quad_local hHP (hasDerivAt_mulVec_local (G.physDyPlus * G.E * P) hv)
  have htot := hE.add ((hdx.add hdy).const_mul (1 - (2 : ℝ) ^ 2))
  have h0 := waveFlow_zero A B v₀ v'₀
  rw [h0.1, h0.2] at htot
  have hfun : (fun s ↦ paperUnscaledWaveEnergy D repairedDirichletL
      (waveFlowV A B v₀ v'₀ s) (waveFlowV' A B v₀ v'₀ s)) = fun s ↦
      paperWaveEnergy D 2 repairedDirichletL (waveFlowV A B v₀ v'₀ s) (waveFlowV' A B v₀ v'₀ s) +
        (1 - (2 : ℝ) ^ 2) *
          (((G.physDxPlus * G.E * P) *ᵥ waveFlowV A B v₀ v'₀ s) ⬝ᵥ
              (G.volumeNormPlus *ᵥ ((G.physDxPlus * G.E * P) *ᵥ waveFlowV A B v₀ v'₀ s)) +
            ((G.physDyPlus * G.E * P) *ᵥ waveFlowV A B v₀ v'₀ s) ⬝ᵥ
              (G.volumeNormPlus *ᵥ ((G.physDyPlus * G.E * P) *ᵥ waveFlowV A B v₀ v'₀ s))) := by
    ext s; simp only [paperUnscaledWaveEnergy_def, paperWaveEnergy_def, sbpNormSq_def,
      sbpInner_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]; ring
  rw [hfun]
  convert htot using 1
  simp only [sbpInner_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]; ring

private lemma gll2_diff_e1_zero_ne :
    (gllDiffMatrix 2 *ᵥ (fun k : Fin 3 ↦ if k = 1 then (1 : ℝ) else 0)) 0 ≠ 0 := by
  have hp : ((Polynomial.X ^ 2 - 1 : Polynomial ℝ)).natDegree ≤ 2 := by compute_degree!
  have h := gllDiffMatrix_mulVec_eval_poly (P := 2) hp
  set α : ℝ := Polynomial.eval (gllRefNodes 2 1) (Polynomial.X ^ 2 - 1 : Polynomial ℝ)
  have heval : (fun i : Fin 3 ↦ Polynomial.eval (gllRefNodes 2 i)
      (Polynomial.X ^ 2 - 1 : Polynomial ℝ)) =
      α • (fun k : Fin 3 ↦ if k = 1 then (1 : ℝ) else 0) := by
    ext k; fin_cases k
    · simp [gllRefNodes_zero]
    · simp [α]
    · have hl := gllRefNodes_last (P := 2) (by decide)
      have h2 : Fin.last 2 = (2 : Fin 3) := rfl
      rw [h2] at hl; simp [hl]
  rw [heval, Matrix.mulVec_smul] at h
  have h0 := congr_fun h 0
  have hd : Polynomial.derivative (Polynomial.X ^ 2 - 1 : Polynomial ℝ) = 2 * Polynomial.X := by
    simp [Polynomial.derivative_sub]; norm_num
  rw [hd] at h0
  simp only [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, gllRefNodes_zero] at h0
  intro hz; rw [hz, mul_zero] at h0; norm_num at h0

private lemma twoBlockCurved_physDyPlus_e4_ne_zero :
    (twoBlockCurvedDomain.toMultiBlockGrid.physDyPlus *ᵥ
        (twoBlockCurvedDomain.toMultiBlockGrid.E *ᵥ (Pi.single 4 (1 : ℝ))))
      (twoBlockPairEquiv 3 ⟨0, (1, 0)⟩) ≠ 0 := by
  set D := twoBlockCurvedDomain
  set G := D.toMultiBlockGrid
  have hE : G.E *ᵥ (Pi.single 4 (1 : ℝ)) =
      fun p : Fin 18 ↦ if p = twoBlockPairEquiv 3 ⟨0, (1, 1)⟩ then 1 else 0 := by
    ext p; rw [MultiBlockGrid.E_def, embeddingMatrix_mulVec, Pi.single_apply]
    fin_cases p <;> rfl
  have hblock : blockRestr (twoBlockPairEquiv 3) 0 *ᵥ (G.E *ᵥ (Pi.single 4 (1 : ℝ))) =
      fun ij : Fin 3 × Fin 3 ↦ if ij = (1, 1) then 1 else 0 := by
    ext ⟨i, j⟩
    rw [Matrix.mulVec, dotProduct, hE,
      Finset.sum_eq_single (twoBlockPairEquiv 3 ⟨0, (1, 1)⟩)]
    · simp only [blockRestr_apply, ↓reduceIte, mul_one]
      by_cases hij : (i, j) = (1, 1)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij; simp
      · have hne : twoBlockPairEquiv 3 ⟨0, (i, j)⟩ ≠ twoBlockPairEquiv 3 ⟨0, (1, 1)⟩ :=
          fun h ↦ hij (eq_of_heq (Sigma.mk.inj ((twoBlockPairEquiv 3).injective h)).2)
        simp [hij, hne]
    · intro p _ hp; simp [hp]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hphys : (G.physDyPlus *ᵥ (G.E *ᵥ (Pi.single 4 (1 : ℝ))))
        (twoBlockPairEquiv 3 ⟨0, (1, 0)⟩) =
      (physDy D.left.D₁ D.left.x D.left.y *ᵥ
        (blockRestr (twoBlockPairEquiv 3) 0 *ᵥ (G.E *ᵥ (Pi.single 4 (1 : ℝ))))) (1, 0) := by
    rw [MultiBlockGrid.physDyPlus_def, blockDiag_def, Matrix.sum_mulVec]
    simp only [Finset.sum_apply, Fin.sum_univ_two, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    have h0 : ∀ v : Fin 3 × Fin 3 → ℝ,
        ((blockRestr (twoBlockPairEquiv 3) 0)ᵀ *ᵥ v) (twoBlockPairEquiv 3 ⟨0, (1, 0)⟩) =
          v (1, 0) := fun v ↦ by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (1, 0)]
      · simp [blockRestr_apply]
      · intro ij _ hij; simp [blockRestr_apply, show twoBlockPairEquiv 3 ⟨0, ij⟩ ≠
          twoBlockPairEquiv 3 ⟨0, (1, 0)⟩ from fun h ↦
            hij (eq_of_heq (Sigma.mk.inj ((twoBlockPairEquiv 3).injective h)).2)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have h1 : ∀ v : Fin 3 × Fin 3 → ℝ,
        ((blockRestr (twoBlockPairEquiv 3) 1)ᵀ *ᵥ v) (twoBlockPairEquiv 3 ⟨0, (1, 0)⟩) = 0 :=
      fun v ↦ by
      rw [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun ij _ ↦ ?_
      have hne : twoBlockPairEquiv 3 ⟨1, ij⟩ ≠ twoBlockPairEquiv 3 ⟨0, (1, 0)⟩ :=
        fun h ↦ by have := congrArg Sigma.fst ((twoBlockPairEquiv 3).injective h); simp at this
      simp [blockRestr_apply, hne]
    change ((blockRestr (twoBlockPairEquiv 3) 0)ᵀ *ᵥ
        (physDy D.left.D₁ D.left.x D.left.y *ᵥ
          (blockRestr (twoBlockPairEquiv 3) 0 *ᵥ (G.E *ᵥ Pi.single 4 (1 : ℝ)))))
        (twoBlockPairEquiv 3 ⟨0, (1, 0)⟩) +
      ((blockRestr (twoBlockPairEquiv 3) 1)ᵀ *ᵥ
        (physDy D.right.D₁ D.right.x D.right.y *ᵥ
          (blockRestr (twoBlockPairEquiv 3) 1 *ᵥ (G.E *ᵥ Pi.single 4 (1 : ℝ)))))
        (twoBlockPairEquiv 3 ⟨0, (1, 0)⟩) = _
    rw [h0, h1, add_zero]
  rw [hphys, hblock, physDy_mulVec]
  rw [show D.left.D₁ = gllDiffMatrix 2 by simp [D, twoBlockCurvedDomain_def],
    show D.left.x = twoBlockCurvedX0 by simp [D, twoBlockCurvedDomain_def],
    show D.left.y = twoBlockCurvedY by simp [D, twoBlockCurvedDomain_def]]
  have hDξ0 : (tensorDξ (gllDiffMatrix 2) *ᵥ
      fun ij : Fin 3 × Fin 3 ↦ if ij = (1, 1) then (1 : ℝ) else 0) (1, 0) = 0 := by
    rw [tensorDξ_mulVec]; exact Finset.sum_eq_zero fun k _ ↦ by simp
  have hDη : (tensorDη (gllDiffMatrix 2) *ᵥ
      fun ij : Fin 3 × Fin 3 ↦ if ij = (1, 1) then (1 : ℝ) else 0) (1, 0) =
      (gllDiffMatrix 2 *ᵥ (fun l : Fin 3 ↦ if l = 1 then (1 : ℝ) else 0)) 0 := by
    rw [tensorDη_mulVec, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; simp
  have hxξ : metricXξ (gllDiffMatrix 2) twoBlockCurvedX0 (1, 0) = 9 / 10 := by
    have hone := congr_fun (gllDiffMatrix_mulVec_eval_poly (P := 2) (p := 1) (by simp)) 1
    have hid := congr_fun (gllDiffMatrix_mulVec_eval_poly (P := 2) (p := Polynomial.X)
      (Polynomial.natDegree_X_le.trans (by decide))) 1
    simp only [Polynomial.eval_one, Polynomial.derivative_one, Polynomial.eval_zero,
      Polynomial.eval_X, Polynomial.derivative_X, Matrix.mulVec, dotProduct, mul_one] at hone hid
    rw [metricXξ_apply, tensorDξ_mulVec]
    have hsum : ∑ k : Fin 3, gllDiffMatrix 2 1 k * twoBlockCurvedX0 (k, 0) =
        (1 + (1 / 10 : ℝ) * gllRefNodes 2 0) * ∑ k : Fin 3, gllDiffMatrix 2 1 k * gllRefNodes 2 k +
        ((1 / 10 : ℝ) * gllRefNodes 2 0) * ∑ k : Fin 3, gllDiffMatrix 2 1 k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [twoBlockCurvedX0_def]; dsimp only; ring
    rw [hsum, hid, hone, gllRefNodes_zero]; norm_num
  have hJne : metricJacobian (gllDiffMatrix 2) twoBlockCurvedX0 twoBlockCurvedY (1, 0) ≠ 0 :=
    (twoBlockCurvedDomain_conforming.2.2.2.2.2.1 (1, 0)).ne'
  rw [hDξ0, hDη, hxξ, mul_zero, sub_zero]
  exact mul_ne_zero (inv_ne_zero hJne) (mul_ne_zero (by norm_num) gll2_diff_e1_zero_ne)

private lemma twoBlockCurved_bdry3Extract_e4 :
    twoBlockCurvedDomain.bdry3Extract *ᵥ Pi.single 4 (1 : ℝ) = 0 := by
  ext r; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
  cases hrs : finSumFinEquiv.symm r with
  | inl j =>
    rw [finSumFinEquiv.symm_apply_eq.mp hrs, finSumFinEquiv_apply_left,
      Finset.sum_eq_single (4 : Fin 15)]
    · rw [bdry3Extract_castAdd (by decide) twoBlockCurvedDomain j 4]
      have hq : twoBlockCurvedDomain.φ (twoBlockPairEquiv 3 ⟨0, (0, j)⟩) ≠ 4 := by
        fin_cases j <;> decide
      simp [hq]
    · intro q _ hq; simp [hq]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | inr j =>
    rw [finSumFinEquiv.symm_apply_eq.mp hrs, finSumFinEquiv_apply_right,
      Finset.sum_eq_single (4 : Fin 15)]
    · rw [bdry3Extract_natAdd (by decide) twoBlockCurvedDomain j 4]
      have hq : twoBlockCurvedDomain.φ (twoBlockPairEquiv 3 ⟨1, (2, j)⟩) ≠ 4 := by
        fin_cases j <;> decide
      simp [hq]
    · intro q _ hq; simp [hq]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma twoBlockCurved_bdry3Extract_e1_ne :
    twoBlockCurvedDomain.bdry3Extract *ᵥ Pi.single 1 (1 : ℝ) ≠ 0 := by
  intro hz
  have h1 := congr_fun hz (Fin.castAdd 3 1)
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply, Finset.sum_eq_single (1 : Fin 15)] at h1
  · rw [bdry3Extract_castAdd (by decide) twoBlockCurvedDomain 1 1] at h1
    rw [show (⟨0, (by decide : 0 < 3)⟩ : Fin 3) = 0 from rfl] at h1
    have hq : twoBlockCurvedDomain.φ (twoBlockPairEquiv 3 ⟨0, (0, 1)⟩) = 1 := rfl
    rw [hq] at h1; norm_num at h1
  · intro q _ hq; simp [hq]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Erratum 2 counterexample (omitted `c²` in `eq. 47`)**: on `twoBlockCurvedDomain` with wave
speed `c = 2`, there exists a homogeneous wave trajectory `(v, v')` satisfying the repaired
Dirichlet constraint `repairedDirichletL *ᵥ v 0 = 0 ∧ repairedDirichletL *ᵥ v' 0 = 0` whose
unscaled energy (`eq. 47` LHS) has strictly positive time derivative `d > 0` at `t = 0` and
strictly increases (`E_unscaled(0) < E_unscaled(t)`) for some `t > 0`, refuting both the equality
and the `≤ 0` stability inequality in `eq. (47)`. -/
theorem erratum2_unscaledEnergy_counterexample :
    ∃ v v' : ℝ → (Fin 15 → ℝ),
      repairedDirichletL *ᵥ v 0 = 0 ∧ repairedDirichletL *ᵥ v' 0 = 0 ∧
      (∀ t : ℝ, HasDerivAt v (v' t) t ∧
        HasDerivAt v' (paperWaveA twoBlockCurvedDomain 2 repairedDirichletL *ᵥ v t +
          paperWaveB twoBlockCurvedDomain 2 repairedDirichletL *ᵥ v' t) t) ∧
      (∃ d : ℝ, 0 < d ∧
        HasDerivAt (fun s ↦ paperUnscaledWaveEnergy twoBlockCurvedDomain
          repairedDirichletL (v s) (v' s)) d 0) ∧
      (∃ t : ℝ, 0 < t ∧
        paperUnscaledWaveEnergy twoBlockCurvedDomain repairedDirichletL (v 0) (v' 0) <
          paperUnscaledWaveEnergy twoBlockCurvedDomain repairedDirichletL (v t) (v' t)) := by
  let D := twoBlockCurvedDomain
  let G := D.toMultiBlockGrid
  let A := paperWaveA D 2 repairedDirichletL
  let B := paperWaveB D 2 repairedDirichletL
  let v₀ : Fin 15 → ℝ := Pi.single 4 1
  let v'₀ : Fin 15 → ℝ := -v₀
  have hker_v0 : repairedDirichletL *ᵥ v₀ = 0 :=
    repairedDirichletL_mulVec_single fun k ↦ by fin_cases k <;> decide
  have hPv0 : sbpProjection G.reducedVolumeNorm repairedDirichletL *ᵥ v₀ = v₀ :=
    sbpProjection_mulVec_of_ker _ _ hker_v0
  have hPv'0 : sbpProjection G.reducedVolumeNorm repairedDirichletL *ᵥ v'₀ = v'₀ := by
    rw [show v'₀ = -v₀ from rfl, Matrix.mulVec_neg, hPv0]
  have hbdry3 : D.bdry3Extract *ᵥ (sbpProjection G.reducedVolumeNorm repairedDirichletL *ᵥ v'₀) =
      0 := by
    rw [hPv'0, show v'₀ = -v₀ from rfl, Matrix.mulVec_neg,
      show D.bdry3Extract *ᵥ v₀ = 0 from twoBlockCurved_bdry3Extract_e4, neg_zero]
  have hHP :=
    G.volumeNormPlus_posDef (D.toMultiBlockGrid_conforming twoBlockCurvedDomain_conforming)
  have hdx_nn : 0 ≤ sbpNormSq G.volumeNormPlus (G.physDxPlus *ᵥ (G.E *ᵥ v₀)) := by
    rw [sbpNormSq_def, sbpInner_def]
    simpa only [star_trivial] using hHP.posSemidef.dotProduct_mulVec_nonneg _
  have hdy_pos : 0 < sbpNormSq G.volumeNormPlus (G.physDyPlus *ᵥ (G.E *ᵥ v₀)) := by
    rw [sbpNormSq_def, sbpInner_def]
    have hne : G.physDyPlus *ᵥ (G.E *ᵥ v₀) ≠ 0 := fun hz ↦
      twoBlockCurved_physDyPlus_e4_ne_zero (congr_fun hz (twoBlockPairEquiv 3 ⟨0, (1, 0)⟩))
    simpa only [star_trivial] using hHP.dotProduct_mulVec_pos hne
  have hderiv := unscaledEnergy_hasDerivAt_zero v₀ v'₀
  dsimp only at hderiv
  rw [hbdry3, sbpNormSq_def, sbpInner_def, Matrix.mulVec_zero, dotProduct_zero, mul_zero,
    zero_add, hPv0, hPv'0] at hderiv
  have hneg : ∀ (M : Matrix (Fin 18) (Fin 18) ℝ),
      sbpInner G.volumeNormPlus (M *ᵥ (G.E *ᵥ (-v₀))) (M *ᵥ (G.E *ᵥ v₀)) =
        -sbpNormSq G.volumeNormPlus (M *ᵥ (G.E *ᵥ v₀)) := fun M ↦ by
    rw [sbpNormSq_def, sbpInner_def, sbpInner_def, Matrix.mulVec_neg, Matrix.mulVec_neg,
      neg_dotProduct]
  rw [show v'₀ = -v₀ from rfl, hneg G.physDxPlus, hneg G.physDyPlus] at hderiv
  set d := 2 * (1 - (2 : ℝ) ^ 2) *
    (-sbpNormSq G.volumeNormPlus (G.physDxPlus *ᵥ (G.E *ᵥ v₀)) +
      -sbpNormSq G.volumeNormPlus (G.physDyPlus *ᵥ (G.E *ᵥ v₀)))
  have hd_pos : 0 < d := by dsimp only [d]; nlinarith
  have hslope := hderiv.tendsto_slope_zero_right
  have hev : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
      0 < t⁻¹ * (paperUnscaledWaveEnergy D repairedDirichletL
          (waveFlowV A B v₀ v'₀ (0 + t)) (waveFlowV' A B v₀ v'₀ (0 + t)) -
        paperUnscaledWaveEnergy D repairedDirichletL
          (waveFlowV A B v₀ v'₀ 0) (waveFlowV' A B v₀ v'₀ 0)) := by
    simpa [smul_eq_mul] using hslope.eventually (lt_mem_nhds hd_pos)
  obtain ⟨t, hslope_pos, ht_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hinc : paperUnscaledWaveEnergy D repairedDirichletL
        (waveFlowV A B v₀ v'₀ 0) (waveFlowV' A B v₀ v'₀ 0) <
      paperUnscaledWaveEnergy D repairedDirichletL
        (waveFlowV A B v₀ v'₀ t) (waveFlowV' A B v₀ v'₀ t) := by
    rw [zero_add] at hslope_pos
    have hmul := mul_pos ht_pos hslope_pos
    rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
    linarith
  refine ⟨waveFlowV A B v₀ v'₀, waveFlowV' A B v₀ v'₀, ?_, ?_,
    waveFlow_hasDerivAt A B v₀ v'₀, ⟨d, hd_pos, hderiv⟩, ⟨t, ht_pos, hinc⟩⟩
  · rw [(waveFlow_zero A B v₀ v'₀).1]; exact hker_v0
  · rw [(waveFlow_zero A B v₀ v'₀).2, show v'₀ = -v₀ from rfl, Matrix.mulVec_neg, hker_v0,
      neg_zero]

/-- **Erratum 2 counterexample (omitted `c` factor on boundary dissipation in `eq. 47`)**: on
`twoBlockCurvedDomain` at `c = 2`, initializing `v(0) = 0` and `v'(0)` on the non-Dirichlet
west outflow node `(0, (0, 1)) ∈ ∂Ω₃` makes `0 < ‖e_{∂Ω₃} P v'(0)‖_{H_{∂Ω₃}}²` and gives exact
energy derivative `-4 ‖e_{∂Ω₃} P v'(0)‖_{H_{∂Ω₃}}² ≠ -2 ‖e_{∂Ω₃} P v'(0)‖_{H_{∂Ω₃}}²`. -/
theorem erratum2_boundaryDissipation_counterexample :
    ∃ v v' : ℝ → (Fin 15 → ℝ),
      v 0 = 0 ∧ repairedDirichletL *ᵥ v' 0 = 0 ∧
      (∀ t : ℝ, HasDerivAt v (v' t) t ∧
        HasDerivAt v' (paperWaveA twoBlockCurvedDomain 2 repairedDirichletL *ᵥ v t +
          paperWaveB twoBlockCurvedDomain 2 repairedDirichletL *ᵥ v' t) t) ∧
      (let P := sbpProjection twoBlockCurvedDomain.toMultiBlockGrid.reducedVolumeNorm
          repairedDirichletL
        let bdryNorm := sbpNormSq twoBlockCurvedDomain.bdry3Norm
          (twoBlockCurvedDomain.bdry3Extract *ᵥ (P *ᵥ v' 0))
        0 < bdryNorm ∧
          HasDerivAt (fun s ↦ paperUnscaledWaveEnergy twoBlockCurvedDomain
            repairedDirichletL (v s) (v' s)) (-4 * bdryNorm) 0 ∧
          -4 * bdryNorm ≠ -2 * bdryNorm) := by
  let D := twoBlockCurvedDomain
  let G := D.toMultiBlockGrid
  let P := sbpProjection G.reducedVolumeNorm repairedDirichletL
  let A := paperWaveA D 2 repairedDirichletL
  let B := paperWaveB D 2 repairedDirichletL
  let v₀ : Fin 15 → ℝ := 0
  let v'₀ : Fin 15 → ℝ := Pi.single 1 1
  have hker_v'0 : repairedDirichletL *ᵥ v'₀ = 0 :=
    repairedDirichletL_mulVec_single fun k ↦ by fin_cases k <;> decide
  have hPv'0 : P *ᵥ v'₀ = v'₀ := sbpProjection_mulVec_of_ker _ _ hker_v'0
  have hbdry3_ne : D.bdry3Extract *ᵥ (P *ᵥ v'₀) ≠ 0 := by
    rw [hPv'0]; exact twoBlockCurved_bdry3Extract_e1_ne
  have hpos : 0 < sbpNormSq D.bdry3Norm (D.bdry3Extract *ᵥ (P *ᵥ v'₀)) := by
    rw [sbpNormSq_def, sbpInner_def]
    simpa only [star_trivial] using
      (D.bdryNorm_posDef twoBlockCurvedDomain_conforming).2.2.dotProduct_mulVec_pos hbdry3_ne
  have hderiv := unscaledEnergy_hasDerivAt_zero v₀ v'₀
  dsimp only at hderiv
  rw [show v₀ = 0 from rfl] at hderiv
  simp only [Matrix.mulVec_zero, sbpInner_def, dotProduct_zero, add_zero, mul_zero] at hderiv
  have h0 := waveFlow_zero A B v₀ v'₀
  refine ⟨waveFlowV A B v₀ v'₀, waveFlowV' A B v₀ v'₀, h0.1, ?_,
    waveFlow_hasDerivAt A B v₀ v'₀, ?_⟩
  · rw [h0.2]; exact hker_v'0
  · dsimp only; rw [h0.2]
    refine ⟨hpos, ?_, by linarith⟩
    convert hderiv using 1; ring

end Papers.arxiv_2404_09050
