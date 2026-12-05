module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi
   Wu, "Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding",
   arXiv:2401.08550 (v1), https://arxiv.org/abs/2401.08550, DOI:
   https://doi.org/10.22331/q-2025-09-11-1857. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08550.Applications.EhrenfestGaussian
public import Papers.arxiv_2401_08550.Applications.PenaltyChain
public import Papers.arxiv_2401_08550.Perturbative
public import Papers.arxiv_2401_08550.SparseEmbeddings
public import PaperLib.LinearAlgebra.Matrix.BlockEigenvalue
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Real-Space Quantum Dynamics: Fock Truncation, IonQ One-Hot, and QuEra 2D FDM

Formalizes the quantum hardware embeddings for real-space Schrödinger simulation
(`main.tex:652-732`, `appendix.tex:1391-1643`), re-exporting `EhrenfestGaussian` and `PenaltyChain`:

1. **Truncated Fock space (`append:fock_space_truncation`)**: `fockCreate`, `fockAnnihilate`,
   `fockPos`, `fockMom`, `fockPosSq`, `fockMomSq`, Hermiticity, bandwidths (`1` and `2`), and exact
   truncation compression identities.
2. **Unary & penalty-free one-hot Fock embeddings (`append:fock_space_truncation`,
   `append:real-setup`)**: `unaryFockX/P2/X2` (with `-1/2 I` shift on `P2`/`X2`),
   `oneHotFockX/P2/X2`, `IsBlockDiag`, `IsEmbeddingWith`, IonQ generator expansion, and repaired
   `hRealSpaceRepaired` vs. the misprinted `hRealSpaceText` (`main.tex:687`, `appendix.tex:1472`).
3. **2D Dirichlet FDM & QuEra simulation (`append:finite_difference`, `append:quera-antiferro`)**:
   `fdmDirichletD`, `fdmKinetic2D` (`PosDef` via `Matrix.poissonTridiag`),
   `fdmHamiltonian2D`, antiferromagnetic embedding (`antiferroQ_neg_half_fdmDirichletD` and
   `antiferro_fdmKinetic2D_embedding` via `perturbative_composition` and
   `penaltyChain_groundSpace_eq_antiferro`), and QuEra time-rescaling (`appendix.tex:1636-1638`).

## Main declarations

- `Papers.arxiv_2401_08550.fockCreate`, `fockAnnihilate`, `fockPos`, `fockMom`, `fockPosSq`,
  `fockMomSq`, `fockPos_sq_corner`, `fockMom_sq_corner`.
- `Papers.arxiv_2401_08550.unaryFockX`, `unaryFockP2`, `unaryFockX2`, `oneHotFockX_paper`,
  `oneHotFockX`, `oneHotFockP2`, `oneHotFockX2`, `oneHotPenFreeH_realSymm_eq_ionqTerms`.
- `Papers.arxiv_2401_08550.hRealSpaceText`, `hRealSpaceRepaired`,
  `hRealSpaceRepaired_isEmbeddingWith`, `hRealSpaceText_n5_ne_repaired`.
- `Papers.arxiv_2401_08550.fdmDirichletD`, `fdmKinetic2D`, `fdmPotential2D`, `fdmHamiltonian2D`,
  `posDef_fdmKinetic2D`, `antiferroQ_neg_half_fdmDirichletD`, `antiferro_fdmKinetic2D_embedding`,
  `queraEffectiveTime`, `queraScaledPhi`, `quera_time_rescaling_exp_eq`.

## Source correspondence

Corresponds to `arXiv:2401.08550v2`, `main.tex:652-732` and `appendix.tex:1391-1643`.

## Formalization notes

1. In `appendix.tex:1456`, `Q^{\mathrm{one-hot}}_{\hat{x}}` uses the penalty-form `X_{j+1} X_j`
   (which is not block-diagonal on the one-hot subspace: `oneHotFockX_paper_not_isBlockDiag`)
   instead of the penalty-free `(X_{j+1} X_j + Y_{j+1} Y_j)/2` used in `main.tex:685` and
   `appendix.tex:1469`.
2. In `main.tex:687` and `appendix.tex:1472`, `H_{\mathrm{real-space}}` prints `-1/2 Q_{x^2} +
   1/2 Q_x` instead of `+ Q_{x^2} - 1/2 Q_x` for `f(x) = x^2 - (1/2)x` (`hRealSpaceRepaired` vs.
   `hRealSpaceText_n5_ne_repaired`).
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

noncomputable section

/-! ### 1. Truncated Fock Space Operators (`append:fock_space_truncation`) -/

/-- Truncated `N × N` bosonic creation operator `â†` (`appendix.tex:1407`). -/
def fockCreate (N : ℕ) : TargetOp (Fin N) :=
  Matrix.of fun i j ↦ if i.1 = j.1 + 1 then (Real.sqrt ((j.1 : ℝ) + 1) : ℂ) else 0

theorem fockCreate_def (N : ℕ) : fockCreate N =
    Matrix.of fun i j ↦ if i.1 = j.1 + 1 then (Real.sqrt ((j.1 : ℝ) + 1) : ℂ) else 0 := by
  unfold fockCreate; rfl

@[simp, grind =] theorem fockCreate_apply (N : ℕ) (i j : Fin N) : fockCreate N i j =
    if i.1 = j.1 + 1 then (Real.sqrt ((j.1 : ℝ) + 1) : ℂ) else 0 := by unfold fockCreate; rfl

/-- Truncated `N × N` bosonic annihilation operator `â` (`appendix.tex:1412`). -/
def fockAnnihilate (N : ℕ) : TargetOp (Fin N) :=
  Matrix.of fun i j ↦ if j.1 = i.1 + 1 then (Real.sqrt ((i.1 : ℝ) + 1) : ℂ) else 0

theorem fockAnnihilate_def (N : ℕ) : fockAnnihilate N =
    Matrix.of fun i j ↦ if j.1 = i.1 + 1 then (Real.sqrt ((i.1 : ℝ) + 1) : ℂ) else 0 := by
  unfold fockAnnihilate; rfl

@[simp, grind =] theorem fockAnnihilate_apply (N : ℕ) (i j : Fin N) : fockAnnihilate N i j =
    if j.1 = i.1 + 1 then (Real.sqrt ((i.1 : ℝ) + 1) : ℂ) else 0 := by
  unfold fockAnnihilate; rfl

theorem fockAnnihilate_eq_conjTranspose (N : ℕ) : fockAnnihilate N = (fockCreate N)ᴴ := by
  ext i j; simp only [fockAnnihilate_apply, Matrix.conjTranspose_apply, fockCreate_apply]
  split_ifs <;> simp

/-- Truncated `N × N` Fock position operator `x̂ = (1/√2)(â† + â)` (`appendix.tex:1441`). -/
def fockPos (N : ℕ) : TargetOp (Fin N) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (fockCreate N + fockAnnihilate N)

theorem fockPos_def (N : ℕ) :
    fockPos N = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (fockCreate N + fockAnnihilate N) := by
  unfold fockPos; rfl

/-- Truncated `N × N` Fock momentum operator `p̂ = (i/√2)(â† - â)` (`appendix.tex:1422, 1427`). -/
def fockMom (N : ℕ) : TargetOp (Fin N) :=
  (Complex.I / (Real.sqrt 2 : ℂ)) • (fockCreate N - fockAnnihilate N)

theorem fockMom_def (N : ℕ) :
    fockMom N = (Complex.I / (Real.sqrt 2 : ℂ)) • (fockCreate N - fockAnnihilate N) := by
  unfold fockMom; rfl

/-- Truncated `N × N` Fock squared position operator `x̂^2` (`appendix.tex:1443`). -/
def fockPosSq (N : ℕ) : TargetOp (Fin N) :=
  Matrix.of fun i j ↦
    if i = j then (((2 * (i.1 : ℝ) + 1) / 2 : ℝ) : ℂ)
    else if i.1 + 2 = j.1 then ((Real.sqrt (((i.1 : ℝ) + 1) * ((i.1 : ℝ) + 2)) / 2 : ℝ) : ℂ)
    else if j.1 + 2 = i.1 then ((Real.sqrt (((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2)) / 2 : ℝ) : ℂ)
    else 0

theorem fockPosSq_def (N : ℕ) : fockPosSq N = Matrix.of fun i j ↦
    if i = j then (((2 * (i.1 : ℝ) + 1) / 2 : ℝ) : ℂ)
    else if i.1 + 2 = j.1 then ((Real.sqrt (((i.1 : ℝ) + 1) * ((i.1 : ℝ) + 2)) / 2 : ℝ) : ℂ)
    else if j.1 + 2 = i.1 then ((Real.sqrt (((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2)) / 2 : ℝ) : ℂ)
    else 0 := by unfold fockPosSq; rfl

/-- Truncated `N × N` Fock squared momentum operator `p̂^2` (`appendix.tex:1442`). -/
def fockMomSq (N : ℕ) : TargetOp (Fin N) :=
  Matrix.of fun i j ↦
    if i = j then (((2 * (i.1 : ℝ) + 1) / 2 : ℝ) : ℂ)
    else if i.1 + 2 = j.1 then -((Real.sqrt (((i.1 : ℝ) + 1) * ((i.1 : ℝ) + 2)) / 2 : ℝ) : ℂ)
    else if j.1 + 2 = i.1 then -((Real.sqrt (((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2)) / 2 : ℝ) : ℂ)
    else 0

theorem fockMomSq_def (N : ℕ) : fockMomSq N = Matrix.of fun i j ↦
    if i = j then (((2 * (i.1 : ℝ) + 1) / 2 : ℝ) : ℂ)
    else if i.1 + 2 = j.1 then -((Real.sqrt (((i.1 : ℝ) + 1) * ((i.1 : ℝ) + 2)) / 2 : ℝ) : ℂ)
    else if j.1 + 2 = i.1 then -((Real.sqrt (((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2)) / 2 : ℝ) : ℂ)
    else 0 := by unfold fockMomSq; rfl

@[simp] theorem isHermitian_fockPos (N : ℕ) : (fockPos N).IsHermitian := by
  rw [fockPos_def, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.conjTranspose_add, fockAnnihilate_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, add_comm]

@[simp] theorem isHermitian_fockMom (N : ℕ) : (fockMom N).IsHermitian := by
  rw [fockMom_def, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, map_div₀,
    Complex.conj_I, Complex.conj_ofReal, Matrix.conjTranspose_sub,
    fockAnnihilate_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  ext i j; simp; ring

@[simp] theorem isHermitian_fockPosSq (N : ℕ) : (fockPosSq N).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, fockPosSq_def, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    by_cases h1 : i.1 + 2 = j.1
    · simp [h1, show ¬ j.1 + 2 = i.1 by omega]
    · by_cases h2 : j.1 + 2 = i.1 <;> simp [h1, h2]

@[simp] theorem isHermitian_fockMomSq (N : ℕ) : (fockMomSq N).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, fockMomSq_def, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    by_cases h1 : i.1 + 2 = j.1
    · simp [h1, show ¬ j.1 + 2 = i.1 by omega]
    · by_cases h2 : j.1 + 2 = i.1 <;> simp [h1, h2]

theorem isBandMatrix_fockPos (N : ℕ) : IsBandMatrix 1 (fockPos N) := fun i j hij ↦ by
  simp only [fockPos_def, Matrix.smul_apply, Matrix.add_apply, fockCreate_apply,
    fockAnnihilate_apply, smul_eq_mul]; split_ifs <;> [omega; omega; omega; simp]

theorem isBandMatrix_fockMom (N : ℕ) : IsBandMatrix 1 (fockMom N) := fun i j hij ↦ by
  simp only [fockMom_def, Matrix.smul_apply, Matrix.sub_apply, fockCreate_apply,
    fockAnnihilate_apply, smul_eq_mul]; split_ifs <;> [omega; omega; omega; simp]

theorem isBandMatrix_fockPosSq (N : ℕ) : IsBandMatrix 2 (fockPosSq N) := fun i j hij ↦ by
  simp only [fockPosSq_def, Matrix.of_apply]
  by_cases h1 : i = j
  · subst h1; simp at hij
  · simp only [h1, ↓reduceIte]; split_ifs <;> [omega; omega; rfl]

theorem isBandMatrix_fockMomSq (N : ℕ) : IsBandMatrix 2 (fockMomSq N) := fun i j hij ↦ by
  simp only [fockMomSq_def, Matrix.of_apply]
  by_cases h1 : i = j
  · subst h1; simp at hij
  · simp only [h1, ↓reduceIte]; split_ifs <;> [omega; omega; rfl]

private lemma fockCreate_sq_corner (N : ℕ) (i j : Fin N) :
    (fockCreate (N + 1) * fockCreate (N + 1)) i.castSucc j.castSucc =
      if j.1 + 2 = i.1 then (Real.sqrt (((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2)) : ℂ) else 0 := by
  rw [Matrix.mul_apply]; by_cases h : j.1 + 2 = i.1
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨j.1 + 1, by omega⟩
      (fun k _ hk ↦ by
        simp only [fockCreate_apply, Fin.val_castSucc]
        by_cases h2 : k.1 = j.1 + 1
        · exact absurd (Fin.ext h2) hk
        · simp [h2])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp only [fockCreate_apply, Fin.val_castSucc, h, ↓reduceIte]
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
    congr 2; push_cast; ring
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [fockCreate_apply, Fin.val_castSucc]; split_ifs <;> [omega; simp; simp; simp]

private lemma fockAnnihilate_sq_corner (N : ℕ) (i j : Fin N) :
    (fockAnnihilate (N + 1) * fockAnnihilate (N + 1)) i.castSucc j.castSucc =
      if i.1 + 2 = j.1 then (Real.sqrt (((i.1 : ℝ) + 1) * ((i.1 : ℝ) + 2)) : ℂ) else 0 := by
  rw [fockAnnihilate_eq_conjTranspose, ← Matrix.conjTranspose_mul, Matrix.conjTranspose_apply,
    fockCreate_sq_corner]
  split_ifs <;> simp

private lemma fockCreate_mul_annihilate_corner (N : ℕ) (i j : Fin N) :
    (fockCreate (N + 1) * fockAnnihilate (N + 1)) i.castSucc j.castSucc =
      if i = j then (i.1 : ℂ) else 0 := by
  rw [Matrix.mul_apply]; by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, Nat.cast_zero]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [fockCreate_apply, Fin.val_castSucc, hi0]
    · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩
        (fun k _ hk ↦ by
          simp only [fockCreate_apply, fockAnnihilate_apply, Fin.val_castSucc]
          by_cases h1 : i.1 = k.1 + 1
          · exact absurd (Fin.ext (by dsimp; omega)) hk
          · simp [h1])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      have h1 : i.1 = (⟨i.1 - 1, by omega⟩ : Fin (N + 1)).1 + 1 := by dsimp; omega
      simp only [fockCreate_apply, fockAnnihilate_apply, Fin.val_castSucc, ← h1, ↓reduceIte]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Nat.cast_sub (by omega)]
      push_cast; ring
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [fockCreate_apply, fockAnnihilate_apply, Fin.val_castSucc]
    by_cases h1 : i.1 = k.1 + 1
    · have h2 : j.1 ≠ k.1 + 1 := fun eq ↦ hij (Fin.ext (by omega))
      simp [h1, h2]
    · simp [h1]

private lemma fockAnnihilate_mul_create_corner (N : ℕ) (i j : Fin N) :
    (fockAnnihilate (N + 1) * fockCreate (N + 1)) i.castSucc j.castSucc =
      if i = j then ((i.1 : ℂ) + 1) else 0 := by
  rw [Matrix.mul_apply]; by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    rw [Finset.sum_eq_single ⟨i.1 + 1, by omega⟩
      (fun k _ hk ↦ by
        simp only [fockAnnihilate_apply, fockCreate_apply, Fin.val_castSucc]
        by_cases h1 : k.1 = i.1 + 1
        · exact absurd (Fin.ext h1) hk
        · simp [h1])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp only [fockAnnihilate_apply, fockCreate_apply, Fin.val_castSucc, ↓reduceIte]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [fockAnnihilate_apply, fockCreate_apply, Fin.val_castSucc]
    by_cases h1 : k.1 = i.1 + 1
    · have h2 : i.1 ≠ j.1 := fun eq ↦ hij (Fin.ext eq)
      simp [h1, h2]
    · simp [h1]

/-- Exact truncation identity (`appendix.tex:1441-1443`): `(fockPos (N + 1)) ^ 2` restricted to
the leading `N × N` block equals `fockPosSq N`. -/
theorem fockPos_sq_corner (N : ℕ) (i j : Fin N) :
    (fockPos (N + 1) * fockPos (N + 1)) i.castSucc j.castSucc = fockPosSq N i j := by
  have hc : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have hmul : fockPos (N + 1) * fockPos (N + 1) = ((1 / 2 : ℝ) : ℂ) •
      (fockCreate (N + 1) * fockCreate (N + 1) + fockCreate (N + 1) * fockAnnihilate (N + 1) +
        fockAnnihilate (N + 1) * fockCreate (N + 1) +
        fockAnnihilate (N + 1) * fockAnnihilate (N + 1)) := by
    rw [fockPos_def, smul_mul_smul_comm, hc, add_mul, mul_add, mul_add]; congr 1; abel
  rw [hmul, Matrix.smul_apply, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
    fockCreate_sq_corner, fockCreate_mul_annihilate_corner, fockAnnihilate_mul_create_corner,
    fockAnnihilate_sq_corner, fockPosSq_def, Matrix.of_apply, smul_eq_mul]
  rcases eq_or_ne i j with rfl | hij
  · simp; ring
  · simp only [hij, ↓reduceIte, add_zero]
    by_cases h1 : i.1 + 2 = j.1
    · simp [h1, show ¬ j.1 + 2 = i.1 by omega]; ring
    · by_cases h2 : j.1 + 2 = i.1
      · simp [h1, h2]; ring
      · simp [h1, h2]

/-- Exact truncation identity (`appendix.tex:1441-1442`): `(fockMom (N + 1)) ^ 2` restricted to
the leading `N × N` block equals `fockMomSq N`. -/
theorem fockMom_sq_corner (N : ℕ) (i j : Fin N) :
    (fockMom (N + 1) * fockMom (N + 1)) i.castSucc j.castSucc = fockMomSq N i j := by
  have hc : (Complex.I / (Real.sqrt 2 : ℂ)) * (Complex.I / (Real.sqrt 2 : ℂ)) =
      ((-1 / 2 : ℝ) : ℂ) := by
    rw [div_mul_div_comm, Complex.I_mul_I, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have hmul : fockMom (N + 1) * fockMom (N + 1) = ((-1 / 2 : ℝ) : ℂ) •
      (fockCreate (N + 1) * fockCreate (N + 1) - fockCreate (N + 1) * fockAnnihilate (N + 1) -
        fockAnnihilate (N + 1) * fockCreate (N + 1) +
        fockAnnihilate (N + 1) * fockAnnihilate (N + 1)) := by
    rw [fockMom_def, smul_mul_smul_comm, hc, sub_mul, mul_sub, mul_sub]; congr 1; abel
  rw [hmul, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply,
    fockCreate_sq_corner, fockCreate_mul_annihilate_corner, fockAnnihilate_mul_create_corner,
    fockAnnihilate_sq_corner, fockMomSq_def, Matrix.of_apply, smul_eq_mul]
  rcases eq_or_ne i j with rfl | hij
  · simp; ring
  · simp only [hij, ↓reduceIte, sub_zero]
    by_cases h1 : i.1 + 2 = j.1
    · simp [h1, show ¬ j.1 + 2 = i.1 by omega]; ring
    · by_cases h2 : j.1 + 2 = i.1
      · simp [h1, h2]; ring
      · simp [h1, h2]

/-! ### 2. Unary & Penalty-Free One-Hot Fock Embeddings (`append:real-setup`) -/

private lemma sum_lt_add_const {α : Type*} [AddCommMonoid α] {N d : ℕ} (hd : 1 ≤ d)
    (f : Fin (N - d) → α) :
    (∑ j : Fin N, ∑ k : Fin N,
      if h : j.1 < k.1 ∧ k.1 = j.1 + d then f ⟨j.1, by omega⟩ else 0) =
      ∑ j : Fin (N - d), f j := by
  have hsum : ∀ j : Fin N, (∑ k : Fin N,
      if h : j.1 < k.1 ∧ k.1 = j.1 + d then f ⟨j.1, by omega⟩ else 0) =
      if hj : j.1 < N - d then f ⟨j.1, hj⟩ else 0 := fun j ↦ by
    by_cases hj : j.1 < N - d
    · split_ifs
      rw [Finset.sum_eq_single ⟨j.1 + d, by omega⟩
        (fun k _ hk ↦ by
          split_ifs with hc
          · exact absurd (Fin.ext hc.2) hk
          · rfl)
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      split_ifs with hc
      · rfl
      · exfalso; exact hc ⟨by dsimp; omega, rfl⟩
    · split_ifs
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hc
      · have := k.isLt; omega
      · rfl
  simp_rw [hsum]
  rcases lt_or_ge N d with hlt | hle
  · rw [Finset.sum_eq_zero (fun j _ ↦ by
      split_ifs
      · omega
      · rfl)]
    exact (Finset.sum_eq_zero fun j _ ↦ absurd j.2 (by omega)).symm
  · obtain ⟨m, rfl⟩ : ∃ m, N = m + d := ⟨N - d, by omega⟩
    rw [Fin.sum_univ_add]
    have hz : (∑ i : Fin d, if hj : (Fin.natAdd m i).1 < m + d - d then
        f ⟨(Fin.natAdd m i).1, hj⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with hj
        · exfalso; simp only [Fin.val_natAdd] at hj; omega
        · rfl
    rw [hz, add_zero]
    refine Finset.sum_bij (fun (j : Fin m) _ ↦ ⟨j.1, by omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ ↦ by
        simp only [Fin.val_castAdd]
        split_ifs with hc
        · rfl
        · omega)

/-- Unary Fock position embedding (`appendix.tex:1448`). -/
def unaryFockX (N : ℕ) : QubitOp (N - 1) :=
  ∑ j : Fin (N - 1), ((Real.sqrt ((j.1 : ℝ) + 1) / Real.sqrt 2 : ℝ) : ℂ) • pauliXAt j

/-- Unary Fock kinetic embedding (`appendix.tex:1449`, global shift `-1/2 I` discarded). -/
def unaryFockP2 (N : ℕ) : QubitOp (N - 1) :=
  (∑ j : Fin (N - 1), numberOpAt j) - ((1 / 2 : ℝ) : ℂ) • ∑ j : Fin (N - 2),
    (Real.sqrt (((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2)) : ℂ) •
      (pauliXAt ⟨j.1 + 1, by omega⟩ * pauliXAt ⟨j.1, by omega⟩)

/-- Unary Fock squared-position embedding (`appendix.tex:1450`, global shift `-1/2 I` discarded). -/
def unaryFockX2 (N : ℕ) : QubitOp (N - 1) :=
  (∑ j : Fin (N - 1), numberOpAt j) + ((1 / 2 : ℝ) : ℂ) • ∑ j : Fin (N - 2),
    (Real.sqrt (((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2)) : ℂ) •
      (pauliXAt ⟨j.1 + 1, by omega⟩ * pauliXAt ⟨j.1, by omega⟩)

private lemma pauliXRange_succ_self {q : ℕ} (k : ℕ) : pauliXRange (q := q) k k = 1 := by
  induction k with
  | zero => exact pauliXRange_zero _
  | succ k _ =>
    have hspec : ∀ m, m ≤ k + 1 → pauliXRange (q := q) (k + 1) m = 1 := fun m hm ↦ by
      induction m with
      | zero => exact pauliXRange_zero _
      | succ m ihm =>
        rw [pauliXRange_succ]; split_ifs with h
        · exact absurd h.1 (by omega)
        · exact ihm (by omega)
    exact hspec (k + 1) le_rfl

private lemma pauliXRange_succ_succ_mul {q j : ℕ} (hj : j + 1 < q) :
    pauliXRange (q := q) (j + 1) (j + 2) * pauliXAt ⟨j, by omega⟩ =
      pauliXAt ⟨j + 1, hj⟩ * pauliXAt ⟨j, by omega⟩ := by
  rw [pauliXRange_succ]
  split_ifs with h
  · rw [pauliXRange_succ_self, Matrix.mul_one]
  · omega

private lemma unaryQ_fockDiagBand {N : ℕ} (hN : 1 ≤ N) (A : TargetOp (Fin N)) (s : ℝ)
    (hdiag : ∀ j : Fin N, A j j = (((2 * (j.1 : ℝ) + 1) / 2 : ℝ) : ℂ))
    (hoff : ∀ j k : Fin N, j.1 < k.1 → A j k = if k.1 = j.1 + 2 then
      ((s * Real.sqrt (((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2)) / 2 : ℝ) : ℂ) else 0) :
    unaryQ A = ((1 / 2 : ℝ) : ℂ) • (1 : QubitOp (N - 1)) +
      ((∑ j : Fin (N - 1), numberOpAt j) + ((s / 2 : ℝ) : ℂ) • ∑ j : Fin (N - 2),
        (Real.sqrt (((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2)) : ℂ) •
          (pauliXAt ⟨j.1 + 1, by omega⟩ * pauliXAt ⟨j.1, by omega⟩)) := by
  rw [unaryQ_def]; simp only [hN, ↓reduceDIte]
  have hc0 : ((A ⟨0, hN⟩ ⟨0, hN⟩).re : ℂ) = ((1 / 2 : ℝ) : ℂ) := by rw [hdiag]; simp
  have hd1 : (∑ j : Fin (N - 1), (((A ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).re -
      (A ⟨j.1, by omega⟩ ⟨j.1, by omega⟩).re : ℝ) : ℂ) • numberOpAt j) =
      ∑ j : Fin (N - 1), numberOpAt j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hdiag, hdiag]; simp; ring_nf; simp
  let F : Fin (N - 2) → QubitOp (N - 1) := fun m ↦ ((s / 2 : ℝ) : ℂ) •
    ((Real.sqrt (((m.1 : ℝ) + 1) * ((m.1 : ℝ) + 2)) : ℂ) •
      (pauliXAt ⟨m.1 + 1, by omega⟩ * pauliXAt ⟨m.1, by omega⟩))
  have hsum : (∑ j : Fin N, ∑ k : Fin N, if hjk : j.1 < k.1 then
      pauliXRange (q := N - 1) (j.1 + 1) k.1 *
        (((A j k).re : ℂ) • pauliXAt ⟨j.1, by omega⟩ -
          ((A j k).im : ℂ) • pauliYAt ⟨j.1, by omega⟩) else 0) =
      ∑ j : Fin N, ∑ k : Fin N, if h : j.1 < k.1 ∧ k.1 = j.1 + 2 then
        F ⟨j.1, by omega⟩ else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : j.1 < k.1
    · by_cases hk : k.1 = j.1 + 2
      · have hk_lt := k.isLt
        have hj2 : j.1 < N - 2 := by omega
        split_ifs with hc1
        · rw [hoff j k hjk]
          have hpx : pauliXRange (q := N - 1) (j.1 + 1) (j.1 + 2) * pauliXAt ⟨j.1, by omega⟩ =
              pauliXAt ⟨j.1 + 1, by omega⟩ * pauliXAt ⟨j.1, by omega⟩ :=
            pauliXRange_succ_succ_mul (by omega)
          simp only [hk, ↓reduceIte, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero,
            zero_smul, sub_zero, Matrix.mul_smul, hpx]
          dsimp only [F]; rw [smul_smul]; congr 1; push_cast; ring
        · exfalso; exact hc1 ⟨hjk, hk⟩
      · split_ifs with hc1
        · exfalso; exact hk hc1.2
        · rw [hoff j k hjk]; simp only [hk, ↓reduceIte]; simp
    · split_ifs with hc
      · exfalso; exact hjk hc.1
      · rfl
  have hoff_eq : (∑ j : Fin N, ∑ k : Fin N, if hjk : j.1 < k.1 then
      pauliXRange (q := N - 1) (j.1 + 1) k.1 *
        (((A j k).re : ℂ) • pauliXAt ⟨j.1, by omega⟩ -
          ((A j k).im : ℂ) • pauliYAt ⟨j.1, by omega⟩) else 0) =
      ((s / 2 : ℝ) : ℂ) • ∑ j : Fin (N - 2),
        (Real.sqrt (((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2)) : ℂ) •
          (pauliXAt ⟨j.1 + 1, by omega⟩ * pauliXAt ⟨j.1, by omega⟩) := by
    rw [hsum, sum_lt_add_const (d := 2) (by norm_num) F, ← Finset.smul_sum]
  rw [hc0, hd1, hoff_eq, add_assoc]

/-- Exact unary compression equalities (`appendix.tex:1448-1452`):
`unaryQ (fockPos N) = unaryFockX N`, `unaryQ (fockMomSq N) = (1/2)•1 + unaryFockP2 N`, and
`unaryQ (fockPosSq N) = (1/2)•1 + unaryFockX2 N`. -/
theorem unaryFock_compress_eq {N : ℕ} (hN : 1 ≤ N) :
    unaryQ (fockPos N) = unaryFockX N ∧
    unaryQ (fockMomSq N) = ((1 / 2 : ℝ) : ℂ) • (1 : QubitOp (N - 1)) + unaryFockP2 N ∧
    unaryQ (fockPosSq N) = ((1 / 2 : ℝ) : ℂ) • (1 : QubitOp (N - 1)) + unaryFockX2 N ∧
    (unaryIsometry N)ᴴ * unaryFockX N * unaryIsometry N = fockPos N ∧
    (unaryIsometry N)ᴴ * unaryFockP2 N * unaryIsometry N = fockMomSq N - ((1 / 2 : ℝ) : ℂ) • 1 ∧
    (unaryIsometry N)ᴴ * unaryFockX2 N * unaryIsometry N = fockPosSq N - ((1 / 2 : ℝ) : ℂ) • 1 := by
  have hX : unaryQ (fockPos N) = unaryFockX N := by
    rw [unaryQ_def, unaryFockX]; simp only [hN, ↓reduceDIte]
    have hd0 : ((fockPos N ⟨0, hN⟩ ⟨0, hN⟩).re : ℂ) • (1 : QubitOp (N - 1)) = 0 := by
      simp [fockPos_def, fockCreate_apply, fockAnnihilate_apply]
    have hd1 : (∑ j : Fin (N - 1), (((fockPos N ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).re -
          (fockPos N ⟨j.1, by omega⟩ ⟨j.1, by omega⟩).re : ℝ) : ℂ) • numberOpAt j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [fockPos_def, fockCreate_apply, fockAnnihilate_apply]
    let F : Fin (N - 1) → QubitOp (N - 1) := fun m ↦
      ((Real.sqrt ((m.1 : ℝ) + 1) / Real.sqrt 2 : ℝ) : ℂ) • pauliXAt m
    have hsum : (∑ j : Fin N, ∑ k : Fin N, if hjk : j.1 < k.1 then
        pauliXRange (q := N - 1) (j.1 + 1) k.1 *
          (((fockPos N j k).re : ℂ) • pauliXAt ⟨j.1, by omega⟩ -
            ((fockPos N j k).im : ℂ) • pauliYAt ⟨j.1, by omega⟩) else 0) =
        ∑ j : Fin N, ∑ k : Fin N, if h : j.1 < k.1 ∧ k.1 = j.1 + 1 then
          F ⟨j.1, by omega⟩ else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hjk : j.1 < k.1
      · by_cases hk : k.1 = j.1 + 1
        · have hk_lt := k.isLt
          split_ifs with hc1
          · rw [show k.1 = j.1 + 1 from hk, pauliXRange_succ_self, Matrix.one_mul]
            have hc1' : fockCreate N j k = 0 := by simp [fockCreate_apply]; omega
            have ha1 : fockAnnihilate N j k = (Real.sqrt ((j.1 : ℝ) + 1) : ℂ) := by
              simp [fockAnnihilate_apply, hk]
            have hval : fockPos N j k = ((Real.sqrt ((j.1 : ℝ) + 1) / Real.sqrt 2 : ℝ) : ℂ) := by
              simp only [fockPos_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hc1', ha1,
                zero_add]
              push_cast; ring
            rw [hval]; simp [F]
          · exfalso; exact hc1 ⟨hjk, hk⟩
        · have h0 : fockPos N j k = 0 := by
            simp [fockPos_def, fockCreate_apply, fockAnnihilate_apply]
            split_ifs <;> simp; omega
          split_ifs with hc2
          · exfalso; exact hk hc2.2
          · simp [h0]
      · split_ifs with hc
        · exfalso; exact hjk hc.1
        · rfl
    rw [hd0, hd1, add_zero, zero_add, hsum, sum_lt_add_const (d := 1) le_rfl F]
  have hP2 : unaryQ (fockMomSq N) =
      ((1 / 2 : ℝ) : ℂ) • (1 : QubitOp (N - 1)) + unaryFockP2 N := by
    have h := unaryQ_fockDiagBand hN (fockMomSq N) (-1) (fun j ↦ by simp [fockMomSq_def])
      (fun j k hjk ↦ by
        simp only [fockMomSq_def, Matrix.of_apply, Fin.ne_of_lt hjk, ↓reduceIte]
        by_cases h1 : k.1 = j.1 + 2
        · simp only [h1.symm, ↓reduceIte]; push_cast; ring
        · have h2 : ¬ j.1 + 2 = k.1 := fun e ↦ h1 e.symm
          have h3 : ¬ k.1 + 2 = j.1 := by omega
          simp [h1, h2, h3])
    rw [h, unaryFockP2, sub_eq_add_neg]; congr 1
    simp only [show ((-1 : ℝ) / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Complex.ofReal_neg, neg_smul]
  have hX2 : unaryQ (fockPosSq N) =
      ((1 / 2 : ℝ) : ℂ) • (1 : QubitOp (N - 1)) + unaryFockX2 N := by
    have h := unaryQ_fockDiagBand hN (fockPosSq N) 1 (fun j ↦ by simp [fockPosSq_def])
      (fun j k hjk ↦ by
        simp only [fockPosSq_def, Matrix.of_apply, Fin.ne_of_lt hjk, ↓reduceIte]
        by_cases h1 : k.1 = j.1 + 2
        · simp only [h1.symm, ↓reduceIte]; push_cast; ring
        · have h2 : ¬ j.1 + 2 = k.1 := fun e ↦ h1 e.symm
          have h3 : ¬ k.1 + 2 = j.1 := by omega
          simp [h1, h2, h3])
    simpa [unaryFockX2] using h
  have hshift : ∀ {A : TargetOp (Fin N)} {Q : QubitOp (N - 1)}, A.IsHermitian →
      unaryQ A = ((1 / 2 : ℝ) : ℂ) • (1 : QubitOp (N - 1)) + Q →
      (unaryIsometry N)ᴴ * Q * unaryIsometry N = A - ((1 / 2 : ℝ) : ℂ) • 1 := fun hA hq ↦ by
    have hc := unaryQ_compress_eq hA
    rw [hq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      (isIsometry_unaryIsometry N).eq] at hc
    exact eq_sub_of_add_eq' hc
  exact ⟨hX, hP2, hX2, hX ▸ unaryQ_compress_eq (isHermitian_fockPos N),
    hshift (isHermitian_fockMomSq N) hP2, hshift (isHermitian_fockPosSq N) hX2⟩

/-- Literal one-hot Fock `x̂` printed in `appendix.tex:1456` (`oneHotQ (fockPos N)`). -/
def oneHotFockX_paper (N : ℕ) : QubitOp N :=
  ∑ j : Fin (N - 1), ((Real.sqrt ((j.1 : ℝ) + 1) / Real.sqrt 2 : ℝ) : ℂ) •
    (pauliXAt ⟨j.1 + 1, by omega⟩ * pauliXAt ⟨j.1, by omega⟩)

/-- Repaired penalty-free one-hot Fock `x̂` embedding (`main.tex:685`, `appendix.tex:1469`). -/
def oneHotFockX (N : ℕ) : QubitOp N :=
  ((2 : ℂ)⁻¹) • ∑ j : Fin (N - 1), ((Real.sqrt ((j.1 : ℝ) + 1) / Real.sqrt 2 : ℝ) : ℂ) •
    (pauliXAt ⟨j.1 + 1, by omega⟩ * pauliXAt ⟨j.1, by omega⟩ +
      pauliYAt ⟨j.1 + 1, by omega⟩ * pauliYAt ⟨j.1, by omega⟩)

/-- Penalty-free one-hot Fock `p̂^2` embedding (`appendix.tex:1457`). -/
def oneHotFockP2 (N : ℕ) : QubitOp N :=
  (∑ j : Fin N, (((j.1 : ℝ) + 1 / 2 : ℝ) : ℂ) • numberOpAt j) -
    ((1 / 4 : ℝ) : ℂ) • ∑ j : Fin (N - 2),
      (Real.sqrt (((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2)) : ℂ) •
        (pauliXAt ⟨j.1 + 2, by omega⟩ * pauliXAt ⟨j.1, by omega⟩ +
          pauliYAt ⟨j.1 + 2, by omega⟩ * pauliYAt ⟨j.1, by omega⟩)

/-- Penalty-free one-hot Fock `x̂^2` embedding (`appendix.tex:1458`). -/
def oneHotFockX2 (N : ℕ) : QubitOp N :=
  (∑ j : Fin N, (((j.1 : ℝ) + 1 / 2 : ℝ) : ℂ) • numberOpAt j) +
    ((1 / 4 : ℝ) : ℂ) • ∑ j : Fin (N - 2),
      (Real.sqrt (((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2)) : ℂ) •
        (pauliXAt ⟨j.1 + 2, by omega⟩ * pauliXAt ⟨j.1, by omega⟩ +
          pauliYAt ⟨j.1 + 2, by omega⟩ * pauliYAt ⟨j.1, by omega⟩)

private lemma oneHotPenFreeH_fockDiagBand (N : ℕ) (A : TargetOp (Fin N)) (s : ℝ)
    (hdiag : ∀ j : Fin N, A j j = (((2 * (j.1 : ℝ) + 1) / 2 : ℝ) : ℂ))
    (hoff : ∀ j k : Fin N, j.1 < k.1 → A j k = if k.1 = j.1 + 2 then
      ((s * Real.sqrt (((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2)) / 2 : ℝ) : ℂ) else 0) :
    oneHotPenFreeH A =
      (∑ j : Fin N, (((j.1 : ℝ) + 1 / 2 : ℝ) : ℂ) • numberOpAt j) +
        ((s / 4 : ℝ) : ℂ) • ∑ j : Fin (N - 2),
          (Real.sqrt (((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2)) : ℂ) •
            (pauliXAt (q := N) ⟨j.1 + 2, by omega⟩ * pauliXAt ⟨j.1, by omega⟩ +
              pauliYAt (q := N) ⟨j.1 + 2, by omega⟩ * pauliYAt ⟨j.1, by omega⟩) := by
  rw [oneHotPenFreeH_def]
  have hd : (∑ j : Fin N, ((A j j).re : ℂ) • numberOpAt j) =
      ∑ j : Fin N, (((j.1 : ℝ) + 1 / 2 : ℝ) : ℂ) • numberOpAt j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hdiag]; simp; ring_nf
  let F : Fin (N - 2) → QubitOp N := fun m ↦ ((s / 2 : ℝ) : ℂ) •
    ((Real.sqrt (((m.1 : ℝ) + 1) * ((m.1 : ℝ) + 2)) : ℂ) •
      (pauliXAt (q := N) ⟨m.1 + 2, by omega⟩ * pauliXAt ⟨m.1, by omega⟩ +
       pauliYAt (q := N) ⟨m.1 + 2, by omega⟩ * pauliYAt ⟨m.1, by omega⟩))
  have hsum : (∑ j : Fin N, ∑ k : Fin N, if j < k then
      ((A j k).re : ℂ) • (pauliXAt k * pauliXAt j + pauliYAt k * pauliYAt j) +
        ((A j k).im : ℂ) • (pauliXAt k * pauliYAt j - pauliYAt k * pauliXAt j)
      else 0) =
      ∑ j : Fin N, ∑ k : Fin N, if h : j.1 < k.1 ∧ k.1 = j.1 + 2 then
        F ⟨j.1, by omega⟩ else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : j < k
    · by_cases hk : k.1 = j.1 + 2
      · have hk_lt := k.isLt
        have hj2 : j.1 < N - 2 := by omega
        have hkeq : k = ⟨j.1 + 2, by omega⟩ := Fin.ext hk
        split_ifs with hc
        · rw [hoff j k (Fin.lt_def.mp hjk)]
          simp only [hk, ↓reduceIte]
          rw [congrArg pauliXAt hkeq, congrArg pauliYAt hkeq]
          simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero, zero_smul, add_zero,
            smul_smul, F]
          congr 1; push_cast; ring
        · exfalso; exact hc ⟨Fin.lt_def.mp hjk, hk⟩
      · split_ifs with hc
        · exfalso; exact hk hc.2
        · rw [hoff j k (Fin.lt_def.mp hjk)]; simp only [hk, ↓reduceIte]; simp
    · split_ifs with hc
      · exfalso; exact hjk (Fin.lt_def.mpr hc.1)
      · rfl
  rw [hd, hsum, sum_lt_add_const (d := 2) (by norm_num) F]; dsimp only [F]
  rw [← Finset.smul_sum, smul_smul,
    show ((2 : ℂ)⁻¹) * ((s / 2 : ℝ) : ℂ) = ((s / 4 : ℝ) : ℂ) by push_cast; ring]

theorem oneHotFock_eq_oneHotPenFreeH (N : ℕ) :
    oneHotFockX N = oneHotPenFreeH (fockPos N) ∧
    oneHotFockP2 N = oneHotPenFreeH (fockMomSq N) ∧
    oneHotFockX2 N = oneHotPenFreeH (fockPosSq N) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [oneHotPenFreeH_def, oneHotFockX]
    have hd : (∑ j : Fin N, ((fockPos N j j).re : ℂ) • numberOpAt j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [fockPos_def, fockCreate_apply, fockAnnihilate_apply]
    let F : Fin (N - 1) → QubitOp N := fun m ↦
      ((Real.sqrt ((m.1 : ℝ) + 1) / Real.sqrt 2 : ℝ) : ℂ) •
        (pauliXAt (q := N) ⟨m.1 + 1, by omega⟩ * pauliXAt ⟨m.1, by omega⟩ +
         pauliYAt (q := N) ⟨m.1 + 1, by omega⟩ * pauliYAt ⟨m.1, by omega⟩)
    have hsum : (∑ j : Fin N, ∑ k : Fin N, if j < k then
        ((fockPos N j k).re : ℂ) • (pauliXAt k * pauliXAt j + pauliYAt k * pauliYAt j) +
          ((fockPos N j k).im : ℂ) • (pauliXAt k * pauliYAt j - pauliYAt k * pauliXAt j)
        else 0) =
        ∑ j : Fin N, ∑ k : Fin N, if h : j.1 < k.1 ∧ k.1 = j.1 + 1 then
          F ⟨j.1, by omega⟩ else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hjk : j < k
      · by_cases hk : k.1 = j.1 + 1
        · have hk_lt := k.isLt
          have hkeq : k = ⟨j.1 + 1, by omega⟩ := Fin.ext hk
          split_ifs with hc
          · have hc1 : fockCreate N j k = 0 := by simp [fockCreate_apply]; omega
            have ha1 : fockAnnihilate N j k = (Real.sqrt ((j.1 : ℝ) + 1) : ℂ) := by
              simp [fockAnnihilate_apply, hk]
            have hval : fockPos N j k = ((Real.sqrt ((j.1 : ℝ) + 1) / Real.sqrt 2 : ℝ) : ℂ) := by
              simp only [fockPos_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hc1, ha1,
                zero_add]
              push_cast; ring
            rw [hval, congrArg pauliXAt hkeq, congrArg pauliYAt hkeq]; simp [F]
          · exfalso; exact hc ⟨Fin.lt_def.mp hjk, hk⟩
        · have h0 : fockPos N j k = 0 := by
            simp [fockPos_def, fockCreate_apply, fockAnnihilate_apply]
            split_ifs <;> simp; omega
          split_ifs with hc
          · exfalso; exact hk hc.2
          · simp [h0]
      · split_ifs with hc
        · exfalso; exact hjk (Fin.lt_def.mpr hc.1)
        · rfl
    rw [hd, zero_add, hsum, sum_lt_add_const (d := 1) le_rfl F]
  · have h := oneHotPenFreeH_fockDiagBand N (fockMomSq N) (-1) (fun j ↦ by simp [fockMomSq_def])
      (fun j k hjk ↦ by
        simp only [fockMomSq_def, Matrix.of_apply, Fin.ne_of_lt hjk, ↓reduceIte]
        by_cases h1 : k.1 = j.1 + 2
        · simp only [h1.symm, ↓reduceIte]; push_cast; ring
        · have h2 : ¬ j.1 + 2 = k.1 := fun e ↦ h1 e.symm
          have h3 : ¬ k.1 + 2 = j.1 := by omega
          simp [h1, h2, h3])
    rw [h, oneHotFockP2, sub_eq_add_neg]; congr 1
    simp only [show ((-1 : ℝ) / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Complex.ofReal_neg, neg_smul]
  · have h := oneHotPenFreeH_fockDiagBand N (fockPosSq N) 1 (fun j ↦ by simp [fockPosSq_def])
      (fun j k hjk ↦ by
        simp only [fockPosSq_def, Matrix.of_apply, Fin.ne_of_lt hjk, ↓reduceIte]
        by_cases h1 : k.1 = j.1 + 2
        · simp only [h1.symm, ↓reduceIte]; push_cast; ring
        · have h2 : ¬ j.1 + 2 = k.1 := fun e ↦ h1 e.symm
          have h3 : ¬ k.1 + 2 = j.1 := by omega
          simp [h1, h2, h3])
    exact h.symm

/-- Erratum witness for `appendix.tex:1456`: `oneHotFockX_paper 3` leaks from the one-hot
subspace (`|001⟩ ↦ |111⟩`) and is NOT block-diagonal for `oneHotIsometry 3`. -/
theorem oneHotFockX_paper_not_isBlockDiag :
    ¬ IsBlockDiag (oneHotIsometry 3 * (oneHotIsometry 3)ᴴ) (oneHotFockX_paper 3) := by
  intro hbd
  set P := oneHotIsometry 3 * (oneHotIsometry 3)ᴴ
  have he : (P * oneHotFockX_paper 3 * (1 - P)) (oneHotCode 3 0) (codeBits 3 0b111) = 0 := by
    rw [hbd.1]; simp
  have h111_not : codeBits 3 0b111 ∉ Set.range (oneHotCode 3) := by
    rw [mem_range_oneHotCode_iff]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ codeBits 3 0b111 i = 1) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      fin_cases i <;> rw [codeBits_apply] <;> decide
    rw [hfilt, Finset.card_univ, Fintype.card_fin]; omega
  have hsumP : ∀ τ : QubitBasis 3, P (oneHotCode 3 0) τ = if τ = oneHotCode 3 0 then 1 else 0 :=
    fun τ ↦ by
      dsimp only [P]; rw [oneHotIsometry_def, basisLift_proj_apply (oneHotCode_injective 3)]
      by_cases ht : oneHotCode 3 0 = τ
      · subst ht; simp
      · simp [ht, Ne.symm ht]
  have hsumQ : ∀ ρ : QubitBasis 3,
      (1 - P) ρ (codeBits 3 0b111) = if ρ = codeBits 3 0b111 then 1 else 0 := fun ρ ↦ by
    dsimp only [P]
    rw [Matrix.sub_apply, Matrix.one_apply, oneHotIsometry_def,
      basisLift_proj_apply (oneHotCode_injective 3)]
    by_cases hr : ρ = codeBits 3 0b111
    · subst hr; simp [h111_not]
    · simp [hr]
  have hmat : (P * oneHotFockX_paper 3 * (1 - P)) (oneHotCode 3 0) (codeBits 3 0b111) =
      oneHotFockX_paper 3 (oneHotCode 3 0) (codeBits 3 0b111) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (codeBits 3 0b111)
      (fun ρ _ hρ ↦ by simp [hsumQ ρ, hρ]) (fun h ↦ absurd (Finset.mem_univ _) h), hsumQ]
    simp only [↓reduceIte, mul_one, Matrix.mul_apply]
    rw [Finset.sum_eq_single (oneHotCode 3 0)
      (fun τ _ hτ ↦ by simp [hsumP τ, hτ]) (fun h ↦ absurd (Finset.mem_univ _) h), hsumP]
    simp
  rw [hmat, oneHotFockX_paper, Matrix.sum_apply, Fin.sum_univ_two] at he
  have hterm0 : ((((Real.sqrt ((0 : ℕ) + 1) / Real.sqrt 2 : ℝ) : ℂ) •
      (pauliXAt 1 * pauliXAt 0) : QubitOp 3)) (oneHotCode 3 0) (codeBits 3 0b111) = 0 := by
    rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, mul_eq_zero]; right
    refine Finset.sum_eq_zero fun ρ _ ↦ ?_
    simp only [pauliXAt_apply]
    by_cases h1 : oneHotCode 3 0 = ρ + Pi.single 1 1
    · by_cases h2 : ρ = codeBits 3 0b111 + Pi.single 0 1
      · exfalso
        have h0 := congrFun h2 2; have h1' := congrFun h1 2
        simp only [oneHotCode_apply, codeBits_apply, Pi.add_apply, Pi.single_apply] at h0 h1'
        rw [h0] at h1'; revert h1'; decide
      · simp [h2]
    · simp [h1]
  have hterm1 : ((((Real.sqrt ((1 : ℕ) + 1) / Real.sqrt 2 : ℝ) : ℂ) •
      (pauliXAt 2 * pauliXAt 1) : QubitOp 3)) (oneHotCode 3 0) (codeBits 3 0b111) = 1 := by
    simp only [Matrix.smul_apply, Matrix.mul_apply, pauliXAt_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (codeBits 3 0b101) (fun ρ _ hρ ↦ by
      by_cases h2 : ρ = codeBits 3 0b111 + Pi.single 1 1
      · exfalso; apply hρ; ext i; have := congrFun h2 i
        fin_cases i <;>
          exact this.trans (by
            rw [Pi.add_apply, codeBits_apply, codeBits_apply, Pi.single_apply]; decide)
      · simp [h2])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hA : oneHotCode 3 0 = codeBits 3 0b101 + (Pi.single 2 (1 : ZMod 2) : QubitBasis 3) := by
      ext i; fin_cases i <;>
        (rw [oneHotCode_apply, Pi.add_apply, codeBits_apply, Pi.single_apply]; decide)
    have hB : codeBits 3 0b101 = codeBits 3 0b111 + (Pi.single 1 (1 : ZMod 2) : QubitBasis 3) := by
      ext i; fin_cases i <;>
        (rw [codeBits_apply, Pi.add_apply, codeBits_apply, Pi.single_apply]; decide)
    simp [hA, hB, show ((1 : ℝ) + 1 = 2) by norm_num]
  change ((((Real.sqrt ((0 : ℕ) + 1) / Real.sqrt 2 : ℝ) : ℂ) •
      (pauliXAt 1 * pauliXAt 0) : QubitOp 3)) (oneHotCode 3 0) (codeBits 3 0b111) +
    ((((Real.sqrt ((1 : ℕ) + 1) / Real.sqrt 2 : ℝ) : ℂ) •
      (pauliXAt 2 * pauliXAt 1) : QubitOp 3)) (oneHotCode 3 0) (codeBits 3 0b111) = 0 at he
  rw [hterm0, hterm1, zero_add] at he; exact one_ne_zero he

/-- Every real-symmetric `oneHotPenFreeH A` decomposes directly into IonQ-native `numberOpAt`,
`pauliXAt k * pauliXAt j`, and `pauliYAt k * pauliYAt j` terms (`main.tex:489-492`). -/
theorem oneHotPenFreeH_realSymm_eq_ionqTerms {n : ℕ} (A : TargetOp (Fin n))
    (hreal : ∀ j k : Fin n, (A j k).im = 0) :
    oneHotPenFreeH A =
      (∑ j : Fin n, ((A j j).re : ℂ) • numberOpAt j) +
      ((2 : ℂ)⁻¹) • ∑ j : Fin n, ∑ k : Fin n, if j < k then
        ((A j k).re : ℂ) • (pauliXAt k * pauliXAt j + pauliYAt k * pauliYAt j) else 0 := by
  rw [oneHotPenFreeH_def]; congr 2
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs
  · simp [hreal j k]
  · rfl

private lemma oneHotPenFreeH_add {n : ℕ} (A B : TargetOp (Fin n)) :
    oneHotPenFreeH (A + B) = oneHotPenFreeH A + oneHotPenFreeH B := by
  simp only [oneHotPenFreeH_def]
  have hd : (∑ j : Fin n, (((A + B) j j).re : ℂ) • numberOpAt j) =
      (∑ j : Fin n, ((A j j).re : ℂ) • numberOpAt j) +
      (∑ j : Fin n, ((B j j).re : ℂ) • numberOpAt j) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by simp [add_smul]
  have ho : (∑ j : Fin n, ∑ k : Fin n, if j < k then
      (((A + B) j k).re : ℂ) • (pauliXAt k * pauliXAt j + pauliYAt k * pauliYAt j) +
        (((A + B) j k).im : ℂ) • (pauliXAt k * pauliYAt j - pauliYAt k * pauliXAt j) else 0) =
      (∑ j : Fin n, ∑ k : Fin n, if j < k then
        ((A j k).re : ℂ) • (pauliXAt k * pauliXAt j + pauliYAt k * pauliYAt j) +
          ((A j k).im : ℂ) • (pauliXAt k * pauliYAt j - pauliYAt k * pauliXAt j) else 0) +
      (∑ j : Fin n, ∑ k : Fin n, if j < k then
        ((B j k).re : ℂ) • (pauliXAt k * pauliXAt j + pauliYAt k * pauliYAt j) +
          ((B j k).im : ℂ) • (pauliXAt k * pauliYAt j - pauliYAt k * pauliXAt j) else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      split_ifs <;> [simp [add_smul]; simp]; abel
  rw [hd, ho, smul_add]; abel

private lemma oneHotPenFreeH_smul_real {n : ℕ} (c : ℝ) (A : TargetOp (Fin n)) :
    oneHotPenFreeH ((c : ℂ) • A) = (c : ℂ) • oneHotPenFreeH A := by
  rw [oneHotPenFreeH_def, oneHotPenFreeH_def, smul_add]
  congr 1
  · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]; apply congrArg (· • numberOpAt j)
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_mul]
  · rw [smul_smul, mul_comm (c : ℂ) _, ← smul_smul]
    congr 1
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · simp only [smul_add, smul_smul, Matrix.smul_apply, smul_eq_mul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
        Complex.ofReal_mul]
    · simp only [smul_zero]

/-- Literal `H_real-space` printed in `main.tex:687` and `appendix.tex:1472`. -/
def hRealSpaceText (N : ℕ) : QubitOp N :=
  ((1 / 2 : ℝ) : ℂ) • oneHotFockP2 N - ((1 / 2 : ℝ) : ℂ) • oneHotFockX2 N +
    ((1 / 2 : ℝ) : ℂ) • oneHotFockX N

/-- Repaired `H_real-space` matching `f(x) = x^2 - (1/2)x` (`appendix.tex:1469`). -/
def hRealSpaceRepaired (N : ℕ) : QubitOp N :=
  ((1 / 2 : ℝ) : ℂ) • oneHotFockP2 N + oneHotFockX2 N - ((1 / 2 : ℝ) : ℂ) • oneHotFockX N

theorem hRealSpaceRepaired_isEmbeddingWith (N : ℕ) :
    let H_target : TargetOp (Fin N) :=
      ((1 / 2 : ℝ) : ℂ) • fockMomSq N + fockPosSq N - ((1 / 2 : ℝ) : ℂ) • fockPos N
    hRealSpaceRepaired N = oneHotPenFreeH H_target ∧
    IsEmbeddingWith N 0 0 (hRealSpaceRepaired N) H_target (oneHotIsometry N) 1 := by
  intro H_target
  obtain ⟨hX, hP2, hX2⟩ := oneHotFock_eq_oneHotPenFreeH N
  have hsub := embedding_addition_with
    (embedding_addition_with (embedding_multiplication_with
      (oneHotPenFreeH_isEmbeddingWith (isHermitian_fockMomSq N)) (1 / 2))
      (oneHotPenFreeH_isEmbeddingWith (isHermitian_fockPosSq N)))
    (embedding_multiplication_with
      (oneHotPenFreeH_isEmbeddingWith (isHermitian_fockPos N)) (-1 / 2))
  simp only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0), mul_zero, add_zero] at hsub
  have hRep : hRealSpaceRepaired N =
      ((1 / 2 : ℝ) : ℂ) • oneHotPenFreeH (fockMomSq N) + oneHotPenFreeH (fockPosSq N) +
        ((-1 / 2 : ℝ) : ℂ) • oneHotPenFreeH (fockPos N) := by
    rw [hRealSpaceRepaired, hX, hP2, hX2, sub_eq_add_neg]; congr 1
    ext σ τ; simp; ring
  have hTgt : H_target =
      ((1 / 2 : ℝ) : ℂ) • fockMomSq N + fockPosSq N + ((-1 / 2 : ℝ) : ℂ) • fockPos N := by
    ext i j; simp [H_target, sub_eq_add_neg]; ring
  refine ⟨?_, by rw [hRep, hTgt]; exact hsub⟩
  rw [hRep, hTgt, oneHotPenFreeH_add, oneHotPenFreeH_add, oneHotPenFreeH_smul_real,
    oneHotPenFreeH_smul_real]

/-- Erratum witness for `main.tex:687` / `appendix.tex:1472` at `N = 5`: `hRealSpaceText 5`
compresses to `(1/2) p̂^2 - (1/2) x̂^2 + (1/2) x̂`, differing at entry `(0, 0)` (`0 ≠ 3/4`). -/
theorem hRealSpaceText_n5_ne_repaired :
    ((oneHotIsometry 5)ᴴ * hRealSpaceText 5 * oneHotIsometry 5) 0 0 = 0 ∧
    ((oneHotIsometry 5)ᴴ * hRealSpaceRepaired 5 * oneHotIsometry 5) 0 0 = ((3 / 4 : ℝ) : ℂ) ∧
    (oneHotIsometry 5)ᴴ * hRealSpaceText 5 * oneHotIsometry 5 ≠
      (oneHotIsometry 5)ᴴ * hRealSpaceRepaired 5 * oneHotIsometry 5 := by
  obtain ⟨hX, hP2, hX2⟩ := oneHotFock_eq_oneHotPenFreeH 5
  have htext : (oneHotIsometry 5)ᴴ * hRealSpaceText 5 * oneHotIsometry 5 =
      ((1 / 2 : ℝ) : ℂ) • fockMomSq 5 - ((1 / 2 : ℝ) : ℂ) • fockPosSq 5 +
        ((1 / 2 : ℝ) : ℂ) • fockPos 5 := by
    rw [hRealSpaceText, hX, hP2, hX2]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.smul_mul, oneHotPenFreeH_compress_eq (isHermitian_fockMomSq 5),
      oneHotPenFreeH_compress_eq (isHermitian_fockPosSq 5),
      oneHotPenFreeH_compress_eq (isHermitian_fockPos 5)]
  have hrep : (oneHotIsometry 5)ᴴ * hRealSpaceRepaired 5 * oneHotIsometry 5 =
      ((1 / 2 : ℝ) : ℂ) • fockMomSq 5 + fockPosSq 5 - ((1 / 2 : ℝ) : ℂ) • fockPos 5 := by
    have hE := (hRealSpaceRepaired_isEmbeddingWith 5).2
    rw [isEmbeddingWith_def] at hE
    simpa using sub_eq_zero.mp (norm_le_zero_iff.mp hE.2.2.2.2)
  have h00_t : ((oneHotIsometry 5)ᴴ * hRealSpaceText 5 * oneHotIsometry 5) 0 0 = 0 := by
    rw [htext]
    simp [fockMomSq_def, fockPosSq_def, fockPos_def, fockCreate_apply, fockAnnihilate_apply]
  have h00_r : ((oneHotIsometry 5)ᴴ * hRealSpaceRepaired 5 * oneHotIsometry 5) 0 0 =
      ((3 / 4 : ℝ) : ℂ) := by
    rw [hrep]
    simp [fockMomSq_def, fockPosSq_def, fockPos_def, fockCreate_apply, fockAnnihilate_apply]
    norm_num
  refine ⟨h00_t, h00_r, fun h ↦ ?_⟩
  have h0 := congr_fun₂ h 0 0; rw [h00_t, h00_r] at h0; norm_num at h0

/-! ### 3. 2D Dirichlet Finite Difference, Antiferro Embedding, and QuEra Rescaling -/

/-- 1D central finite-difference Dirichlet Laplacian `D = (1/h^2) tridiag(1, -2, 1)` on `N`
grid points with `h = 1 / (N - 1)` (`eqn:discrete_D`, `appendix.tex:1531`). -/
def fdmDirichletD (N : ℕ) : TargetOp (Fin N) :=
  (-(((N : ℝ) - 1) ^ 2 • Matrix.poissonTridiag N)).map Complex.ofReal

theorem fdmDirichletD_def (N : ℕ) : fdmDirichletD N =
    (-(((N : ℝ) - 1) ^ 2 • Matrix.poissonTridiag N)).map Complex.ofReal := by
  unfold fdmDirichletD; rfl

theorem fdmDirichletD_apply (N : ℕ) (i j : Fin N) :
    let invH2 : ℝ := ((N : ℝ) - 1) ^ 2
    fdmDirichletD N i j =
      if i.1 = j.1 then ((-2 * invH2 : ℝ) : ℂ)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (invH2 : ℂ) else 0 := by
  simp only [fdmDirichletD_def, Matrix.map_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.poissonTridiag_apply]
  split_ifs
  · simp; ring
  · simp
  · simp

theorem isHermitian_fdmDirichletD (N : ℕ) : (fdmDirichletD N).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, fdmDirichletD_def, Matrix.map_apply, Matrix.neg_apply,
    Complex.star_def, Complex.conj_ofReal]
  congr 2; exact congr_fun₂ ((Matrix.isSymm_poissonTridiag N).smul (((N : ℝ) - 1) ^ 2)).eq i j

theorem isBandMatrix_fdmDirichletD (N : ℕ) : IsBandMatrix 1 (fdmDirichletD N) := fun i j hij ↦ by
  rw [fdmDirichletD_apply]; split_ifs <;> [omega; omega; rfl]

/-- 2D FDM kinetic operator `-(1/2) (D ⊗ I + I ⊗ D)` (`eqn:fdm_operator`, `appendix.tex:1543`). -/
def fdmKinetic2D (N : ℕ) : TargetOp (Fin N × Fin N) :=
  -((1 / 2 : ℝ) : ℂ) • (fdmDirichletD N ⊗ₖ 1 + 1 ⊗ₖ fdmDirichletD N)

/-- 2D diagonal potential operator `U |z_j⟩|z_k⟩ = V(z_j, z_k) |z_j⟩|z_k⟩` (`appendix.tex:1546`). -/
def fdmPotential2D (V : ℝ × ℝ → ℝ) (N : ℕ) : TargetOp (Fin N × Fin N) :=
  Matrix.diagonal fun p ↦ (V ((p.1.1 : ℝ) / ((N : ℝ) - 1), (p.2.1 : ℝ) / ((N : ℝ) - 1)) : ℂ)

/-- Full 2D FDM Hamiltonian `Ĥ = -(1/2)(D ⊗ I + I ⊗ D) + U` (`eqn:fdm_operator`). -/
def fdmHamiltonian2D (V : ℝ × ℝ → ℝ) (N : ℕ) : TargetOp (Fin N × Fin N) :=
  fdmKinetic2D N + fdmPotential2D V N

theorem isHermitian_fdmKinetic2D (N : ℕ) : (fdmKinetic2D N).IsHermitian := by
  rw [fdmKinetic2D, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, map_neg,
    Complex.conj_ofReal, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, (isHermitian_fdmDirichletD N).eq, Matrix.conjTranspose_one]

theorem isHermitian_fdmHamiltonian2D (V : ℝ × ℝ → ℝ) (N : ℕ) :
    (fdmHamiltonian2D V N).IsHermitian := by
  refine Matrix.IsHermitian.add (isHermitian_fdmKinetic2D N) ?_
  ext p q; simp only [fdmPotential2D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · simp [hpq, Ne.symm hpq]

private lemma posDef_kronecker_one {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) :
    (A ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef := by
  have heq : A ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) =
      ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ A).submatrix
        (Equiv.prodComm (Fin N) (Fin N)) (Equiv.prodComm (Fin N) (Fin N)) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply, mul_comm]
  rw [heq]; exact hA.one_kronecker.submatrix (Equiv.prodComm (Fin N) (Fin N)).injective

private lemma posDef_map_ofReal {N : ℕ}
    {M : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ} (hM : M.PosDef) :
    (M.map Complex.ofReal).PosDef := by
  obtain ⟨hMsym, hMpos⟩ := Matrix.posDef_iff_dotProduct_mulVec.mp hM
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hsym : ∀ i j : Fin N × Fin N, M i j = M j i := fun i j ↦
    (congr_fun₂ hMsym.eq i j).symm
  refine ⟨by ext i j; simp [hsym i j], fun z hz ↦ ?_⟩
  let x : Fin N × Fin N → ℝ := fun i ↦ (z i).re
  let y : Fin N × Fin N → ℝ := fun i ↦ (z i).im
  have him : (star z ⬝ᵥ (M.map Complex.ofReal) *ᵥ z).im = 0 := by
    simp only [dotProduct, Matrix.mulVec, Complex.im_sum, Finset.mul_sum, Matrix.map_apply,
      Pi.star_apply, Complex.star_def]
    calc ∑ i, ∑ j, (starRingEnd ℂ (z i) * ((M i j : ℂ) * z j)).im
        = ∑ i, ∑ j, (x i * M i j * y j - y i * M i j * x j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
              Complex.ofReal_re, Complex.ofReal_im, x, y]; ring
      _ = (∑ i, ∑ j, x i * M i j * y j) - ∑ j, ∑ i, y i * M i j * x j := by
          simp only [Finset.sum_sub_distrib]; congr 1; exact Finset.sum_comm
      _ = (∑ i, ∑ j, x i * M i j * y j) - ∑ j, ∑ i, x j * M j i * y i := by
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hsym i j]; ring
      _ = 0 := sub_self _
  have hre : (star z ⬝ᵥ (M.map Complex.ofReal) *ᵥ z).re =
      x ⬝ᵥ M *ᵥ x + y ⬝ᵥ M *ᵥ y := by
    simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum, Matrix.map_apply,
      Pi.star_apply, Complex.star_def, x, y]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [Complex.lt_def]; refine ⟨?_, him.symm⟩; rw [Complex.zero_re, hre]
  have hx_nn : 0 ≤ x ⬝ᵥ M *ᵥ x := by
    by_cases hx : x = 0
    · simp [hx]
    · exact le_of_lt (by simpa using hMpos hx)
  have hy_nn : 0 ≤ y ⬝ᵥ M *ᵥ y := by
    by_cases hy : y = 0
    · simp [hy]
    · exact le_of_lt (by simpa using hMpos hy)
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun hy0 ↦ hz (funext fun i ↦ Complex.ext (congrFun hx i) (congrFun hy0 i))
    exact add_pos_of_nonneg_of_pos hx_nn (by simpa using hMpos hy)
  · exact add_pos_of_pos_of_nonneg (by simpa using hMpos hx) hy_nn

/-- `fdmKinetic2D N` is positive definite for all `N ≥ 2` via `Matrix.posDef_poissonTridiag`. -/
theorem posDef_fdmKinetic2D {N : ℕ} (hN : 2 ≤ N) : (fdmKinetic2D N).PosDef := by
  let L : Matrix (Fin N) (Fin N) ℝ := ((N : ℝ) - 1) ^ 2 • Matrix.poissonTridiag N
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hL : L.PosDef := (Matrix.posDef_poissonTridiag N).smul (by positivity)
  have hR : ((1 / 2 : ℝ) • (L ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) +
      (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ L)).PosDef :=
    ((posDef_kronecker_one hL).add hL.one_kronecker).smul (by norm_num : (0 : ℝ) < 1 / 2)
  have hmap : fdmKinetic2D N =
      ((1 / 2 : ℝ) • (L ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) +
        (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ L)).map Complex.ofReal := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [fdmKinetic2D, fdmDirichletD_def, L, Matrix.map_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.neg_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
      simp only [h1, h2, ↓reduceIte, Complex.ofReal_zero, Complex.ofReal_one,
        Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul] <;> ring
  rw [hmap]; exact posDef_map_ofReal hR

/-- Antiferromagnetic embedding of `-(1/2) D` yields `(1/h^2) I - (1 / (2h^2)) ∑ X_j`
(`appendix.tex:1636`), a pure QuEra-native transverse-field operator. -/
theorem antiferroQ_neg_half_fdmDirichletD {N : ℕ} (hN : 1 ≤ N) :
    let invH2 : ℝ := ((N : ℝ) - 1) ^ 2
    antiferroQ (-((1 / 2 : ℝ) : ℂ) • fdmDirichletD N) =
      (invH2 : ℂ) • (1 : QubitOp (N - 1)) -
        ((invH2 / 2 : ℝ) : ℂ) • ∑ j : Fin (N - 1), pauliXAt j := by
  intro invH2
  let A : TargetOp (Fin N) := -((1 / 2 : ℝ) : ℂ) • fdmDirichletD N
  have hdiag_val : ∀ j : Fin N, (A j j).re = invH2 := fun j ↦ by
    have h : A j j = (invH2 : ℂ) := by
      simp only [A, Matrix.smul_apply, smul_eq_mul, fdmDirichletD_apply,
        ↓reduceIte, invH2]
      push_cast; ring
    rw [h, Complex.ofReal_re]
  have hgamma : antiferroGamma (-((1 / 2 : ℝ) : ℂ) • fdmDirichletD N) = invH2 := by
    change antiferroGamma A = invH2
    rw [antiferroGamma_eq_odd_diff hN]
    have hz : (∑ j : Fin (N - 1), if j.1 % 2 = 1 then
        (A ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).re -
          (A ⟨j.1, by omega⟩ ⟨j.1, by omega⟩).re else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> simp [hdiag_val]
    rw [hz, add_zero, hdiag_val]
  rw [antiferroQ_def]; simp only [hN, ↓reduceDIte]; rw [hgamma]
  have hZ0 : (∑ j : Fin (N - 1), ((-1 : ℝ) ^ j.1 *
      ((A ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).re -
        (A ⟨j.1, by omega⟩ ⟨j.1, by omega⟩).re) : ℂ) • numberOpAt j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [hdiag_val]
  have hX_sum : (∑ j : Fin N, ∑ k : Fin N, if hjk : j.1 < k.1 then
      pauliXRange (q := N - 1) (j.1 + 1) k.1 *
        (((A j k).re : ℂ) • pauliXAt ⟨j.1, by omega⟩ -
          ((-1 : ℝ) ^ j.1 * (A j k).im : ℂ) • pauliYAt ⟨j.1, by omega⟩) else 0) =
      ∑ j : Fin N, ∑ k : Fin N, if h : j.1 < k.1 ∧ k.1 = j.1 + 1 then
        -((invH2 / 2 : ℝ) : ℂ) • pauliXAt (q := N - 1) ⟨j.1, by omega⟩ else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : j.1 < k.1
    · simp only [hjk, ↓reduceDIte]
      split_ifs with h2
      · have hk : k.1 = j.1 + 1 := h2.2
        have hPR : pauliXRange (q := N - 1) (j.1 + 1) k.1 = 1 := by rw [hk, pauliXRange_succ_self]
        have h0 : A j k = ((-(invH2 / 2) : ℝ) : ℂ) := by
          simp only [A, Matrix.smul_apply, smul_eq_mul, fdmDirichletD_apply,
            show j.1 ≠ k.1 by omega, ↓reduceIte, Or.inl hk.symm, invH2]
          push_cast; ring
        rw [hPR, Matrix.one_mul, h0, Complex.ofReal_re, Complex.ofReal_im]
        simp [neg_smul]
      · have hne : k.1 ≠ j.1 + 1 := fun hk ↦ h2 ⟨trivial, hk⟩
        have h0 : A j k = 0 := by
          simp [A, fdmDirichletD_apply, show j.1 ≠ k.1 by omega,
            show ¬ (j.1 + 1 = k.1 ∨ k.1 + 1 = j.1) by omega]
        simp [h0]
    · simp only [hjk, ↓reduceDIte]
      split_ifs with h2
      · exact False.elim h2.1
      · rfl
  have hX : (∑ j : Fin N, ∑ k : Fin N, if hjk : j.1 < k.1 then
      pauliXRange (q := N - 1) (j.1 + 1) k.1 *
        (((A j k).re : ℂ) • pauliXAt ⟨j.1, by omega⟩ -
          ((-1 : ℝ) ^ j.1 * (A j k).im : ℂ) • pauliYAt ⟨j.1, by omega⟩) else 0) =
      -((invH2 / 2 : ℝ) : ℂ) • ∑ j : Fin (N - 1), pauliXAt j := by
    rw [hX_sum, sum_lt_add_const (d := 1) le_rfl (fun j : Fin (N - 1) ↦
        -((invH2 / 2 : ℝ) : ℂ) • pauliXAt j),
      ← Finset.smul_sum, neg_smul]
  rw [hZ0, add_zero]; change _ + (∑ j : Fin N, ∑ k : Fin N, if hjk : j.1 < k.1 then
      pauliXRange (q := N - 1) (j.1 + 1) k.1 *
        (((A j k).re : ℂ) • pauliXAt ⟨j.1, by omega⟩ -
          ((-1 : ℝ) ^ j.1 * (A j k).im : ℂ) • pauliYAt ⟨j.1, by omega⟩) else 0) = _
  rw [hX, neg_smul, sub_eq_add_neg]

/-- **End-to-end 2D QuEra Rydberg Antiferromagnetic Perturbative Embedding**: for ALL `N > 1`,
`C6 > 0`, `r > 0`, shifting `rydbergChainPenalty` by its ground energy `E₀` yields an asymptotic
`(2*(N-1), C₁/g, C₂‖R‖/g)`-Hamiltonian embedding of `fdmKinetic2D N` via `perturbative_composition`
and `penaltyChain_groundSpace_eq_antiferro`. -/
theorem antiferro_fdmKinetic2D_embedding {N : ℕ} (hN : 1 < N) {C6 r : ℝ}
    (hC6 : 0 < C6) (hr : 0 < r) :
    let n := N - 1
    let E₀ := (C6 / r ^ 6) * rydbergChainUnitGroundEnergy n
    let Hpen₁ := rydbergChainPenalty C6 r (repairedDetuning C6 r n) - (E₀ : ℂ) • 1
    let Q₁ := antiferroQ (-((1 / 2 : ℝ) : ℂ) • fdmDirichletD N)
    let V := kronIsometry (antiferroIsometry N) (antiferroIsometry N)
    let Hpen := kronQubit Hpen₁ 1 + kronQubit 1 Hpen₁
    let Q := kronQubit Q₁ 1 + kronQubit 1 Q₁
    let R := (1 - V * Vᴴ) * Q * (V * Vᴴ)
    let lam := (247 / 256 : ℝ) * (C6 / r ^ 6)
    let g₀ := (32 * ‖R‖ + 4 * ‖Q‖ + 1) / lam
    0 < g₀ ∧ ∀ g : ℝ, g₀ ≤ g → ∃ (η ε : ℝ) (U : QubitOp (n + n)),
      η ≤ (4 * Real.sqrt 2 * ‖R‖ / lam) / g ∧
      ε ≤ (10 * ‖R‖ / lam) * ‖R‖ / g ∧
      IsEmbeddingWith (n + n) η ε ((g : ℂ) • Hpen + Q) (fdmKinetic2D N) V U := by
  intro n E₀ Hpen₁ Q₁ V Hpen Q R lam g₀
  obtain ⟨_, hground, hexc, _, _⟩ := penaltyChain_groundSpace_eq_antiferro hN hC6 hr
  have hV₁ : IsIsometry (antiferroIsometry N) := isIsometry_antiferroIsometry N
  have hQ₁ : Q₁.IsHermitian := isHermitian_antiferroQ _
  have hHpen₁ : Hpen₁.IsHermitian := Matrix.IsHermitian.sub (isHermitian_rydbergChainPenalty _ _ _)
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_one])
  have hPH₁ : (antiferroIsometry N * (antiferroIsometry N)ᴴ) * Hpen₁ = 0 := by
    have hHV : Hpen₁ * antiferroIsometry N = 0 := by
      ext σ k
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun τ _ ↦ ?_
      by_cases hτ : τ = antiferroCode N k
      · subst hτ
        simp only [Hpen₁, antiferroIsometry_def, basisLift_apply, ↓reduceIte, mul_one,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hσ : σ = antiferroCode N k
        · subst hσ; dsimp only [n, E₀]
          simp only [rydbergChainPenalty_apply, ↓reduceIte, hground k, Complex.ofReal_mul]
          ring
        · simp [rydbergChainPenalty_apply, hσ]
      · simp [antiferroIsometry_def, basisLift_apply, hτ]
    have h0 := congrArg Matrix.conjTranspose hHV
    rw [Matrix.conjTranspose_mul, hHpen₁.eq, Matrix.conjTranspose_zero] at h0
    rw [Matrix.mul_assoc, h0, Matrix.mul_zero]
  have hA₁ : (antiferroIsometry N)ᴴ * Q₁ * antiferroIsometry N =
      -((1 / 2 : ℝ) : ℂ) • fdmDirichletD N :=
    antiferroQ_compress_eq (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, map_neg,
        Complex.conj_ofReal, (isHermitian_fdmDirichletD N).eq])
  have hlam : 0 < lam := mul_pos (by norm_num) (div_pos hC6 (pow_pos hr 6))
  have hS₁ : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) (antiferroIsometry N)))ᗮ,
      lam * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen₁ y, y⟫_ℂ := fun y hy ↦ by
    have hy_code : ∀ k : Fin N, y.ofLp (antiferroCode N k) = 0 := fun k ↦ by
      let eₖ : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (Pi.single k (1 : ℂ))
      have horth := (Submodule.mem_orthogonal _ y).mp hy
        (Matrix.toEuclideanLin (𝕜 := ℂ) (antiferroIsometry N) eₖ) ⟨eₖ, rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
      have hv : ∀ σ : QubitBasis n,
          (Matrix.toEuclideanLin (𝕜 := ℂ) (antiferroIsometry N) eₖ).ofLp σ =
            if σ = antiferroCode N k then 1 else 0 := fun σ ↦ by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          antiferroIsometry_def, basisLift_apply, eₖ]
        rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      simp only [dotProduct] at horth
      simp_rw [Pi.star_apply, hv, apply_ite star, star_one, star_zero] at horth
      rw [Finset.sum_eq_single (antiferroCode N k) (fun σ _ hσ ↦ by simp [hσ])
        (fun h ↦ absurd (Finset.mem_univ _) h)] at horth
      simpa using horth
    have hdiag_y : ∀ σ : QubitBasis n, (Hpen₁ *ᵥ y.ofLp) σ =
        ((rydbergChainEnergy C6 r (repairedDetuning C6 r n) σ - E₀ : ℝ) : ℂ) * y.ofLp σ :=
      fun σ ↦ by
        simp only [Hpen₁, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single σ
          (fun τ _ hτ ↦ by simp [rydbergChainPenalty_apply, Ne.symm hτ])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [rydbergChainPenalty_apply]; ring
    have hre : RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen₁ y, y⟫_ℂ =
        ∑ σ : QubitBasis n,
          (rydbergChainEnergy C6 r (repairedDetuning C6 r n) σ - E₀) * ‖y.ofLp σ‖ ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, RCLike.re_to_complex]
      change (∑ σ : QubitBasis n, y.ofLp σ * star ((Hpen₁ *ᵥ y.ofLp) σ)).re = _
      simp_rw [hdiag_y, Complex.re_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hre, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    by_cases hmem : σ ∈ Set.range (antiferroCode N)
    · rcases hmem with ⟨k, rfl⟩; simp [hy_code k]
    · exact mul_le_mul_of_nonneg_right (by dsimp only [lam, E₀, n]; linarith [(hexc σ hmem).1])
        (sq_nonneg _)
  have hcomp := perturbative_composition hV₁ hV₁ hQ₁ hHpen₁ hPH₁ hQ₁ hHpen₁ hPH₁ hA₁ hA₁
    hlam hlam hS₁ hS₁
  have htarget_eq : (-((1 / 2 : ℝ) : ℂ) • fdmDirichletD N) ⊗ₖ 1 +
      1 ⊗ₖ (-((1 / 2 : ℝ) : ℂ) • fdmDirichletD N) = fdmKinetic2D N := by
    rw [fdmKinetic2D, Matrix.smul_kronecker, Matrix.kronecker_smul, ← smul_add]
  rw [htarget_eq, min_self] at hcomp; exact ⟨hcomp.1, hcomp.2.2.2⟩

/-- Effective unitless simulation time `T_eff = 10^6 * T` (`appendix.tex:1637`). -/
def queraEffectiveTime (T : ℝ) : ℝ := 1e6 * T

/-- Scaled QuEra kinetic amplitude `φ = h^2 Ω / (2π * 10^6)` (`appendix.tex:1638`). -/
def queraScaledPhi (h Ω : ℝ) : ℝ := h ^ 2 * Ω / (2 * Real.pi * 1e6)

/-- Exact QuEra Aquila time-rescaling unitary evolution identity (`appendix.tex:1636-1638`). -/
theorem quera_time_rescaling_exp_eq {q : ℕ} {h : ℝ} (hh : h ≠ 0) (Ω T : ℝ) :
    let Xsum : QubitOp q := ∑ j : Fin q, pauliXAt j
    let H_phys : QubitOp q := -(((Ω / (2 * Real.pi)) / 2 : ℝ) : ℂ) • Xsum
    let H_eff : QubitOp q := -((queraScaledPhi h Ω / (2 * h ^ 2) : ℝ) : ℂ) • Xsum
    NormedSpace.exp ((-Complex.I * (T : ℂ)) • H_phys) =
      NormedSpace.exp ((-Complex.I * (queraEffectiveTime T : ℂ)) • H_eff) := by
  intro Xsum H_phys H_eff
  have hsc : T * ((Ω / (2 * Real.pi)) / 2) =
      queraEffectiveTime T * (queraScaledPhi h Ω / (2 * h ^ 2)) := by
    dsimp [queraEffectiveTime, queraScaledPhi]; field_simp [hh, Real.pi_ne_zero]
  congr 1; simp only [H_phys, H_eff, smul_smul]; apply congrArg (· • Xsum)
  calc (-Complex.I * (T : ℂ)) * -(((Ω / (2 * Real.pi)) / 2 : ℝ) : ℂ)
      = Complex.I * ((T * ((Ω / (2 * Real.pi)) / 2) : ℝ) : ℂ) := by push_cast; ring
    _ = Complex.I * ((queraEffectiveTime T * (queraScaledPhi h Ω / (2 * h ^ 2)) : ℝ) : ℂ) := by
        rw [hsc]
    _ = (-Complex.I * (queraEffectiveTime T : ℂ)) *
          -((queraScaledPhi h Ω / (2 * h ^ 2) : ℝ) : ℂ) := by push_cast; ring

end

end Papers.arxiv_2401_08550
