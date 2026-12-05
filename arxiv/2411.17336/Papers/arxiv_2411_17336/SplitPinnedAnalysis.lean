module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, Dibakar Ghosh, Kevin
   O'Keeffe, "On forced swarmalators that move in higher-dimensional spaces", arXiv:2411.17336
   (v1), https://arxiv.org/abs/2411.17336v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2411_17336.BlockSpectra
public import Papers.arxiv_2411_17336.ErrataCounterexamples
public import Papers.arxiv_2411_17336.Models
public import Papers.arxiv_2411_17336.PinnedAnalysis

/-!
# Linear Stability of Equal- and Unequal-Cluster Split-Pinned States (`arXiv:2411.17336`)

This module formalizes Sections IV.A.2, IV.B.2, and the Split Pinned row of Table 2 (`table2`)
of Anwar, Ghosh, and O'Keeffe (`arXiv:2411.17336v1`, `main-v2.tex`) for arbitrary spatial
dimension `p : ℕ` together with 1D (`p = 1`), 2D (`p = 2`), and 3D (`p = 3`) specializations,
building on `PinnedAnalysis.lean` and `ErrataCounterexamples.lean`:

1. **Equal-cluster split-pinned state (`p : ℕ`, `N = 2m`, `m > 0`)**:
   `splitPinnedPos m p C` and `splitPinnedPhase m` form an unconditional equilibrium
   (`isPeriodicEquilibrium_splitPinned`) whose partial derivatives (`HasFDerivAt` and
   `HasDerivAt`) match `splitPinnedJacobian p m K F` (including off-diagonal phase entry
   `p * K / (2m)`, proved in `splitPinned_offDiag_hasDerivAt`). Within-cluster eigenvalues
   `-(F + pK)` and `F - pK` are both strictly negative iff `F < pK` for `0 < F`
   (`splitPinned_withinCluster_stable_iff`), while the larger inter-cluster eigenvalue
   `(-pK + √(4F² + p²K²)) / 2` is strictly positive whenever `F ≠ 0`
   (`splitPinned_pos_eigenvalue`).
2. **General unequal-cluster split-pinned state (`m₁, m₂ > 0`, `N = m₁ + m₂`)**:
   Unconditional equilibrium (`isPeriodicEquilibrium_unequalSplitPinned`), exact Jacobian
   `unequalSplitPinnedJacobian` matching `normPeriodicJacobian`, characteristic polynomial and
   eigenvalue root multiset of `unequalSplitPinnedPhaseBlock` (reusing `ErrataCounterexamples`),
   and exact stability equivalence `F < (p : ℝ) * K * (((m₁ : ℝ) - m₂) / (m₁ + m₂))`
   (`unequalSplitPinned_stability_iff`), requiring `m₂ < m₁` and implying `F < pK`.

## Main declarations

- `Papers.arxiv_2411_17336.unequalSplitPinnedPos`, `unequalSplitPinnedPhase`,
  `splitPinnedPos`, `splitPinnedPhase`.
- `Papers.arxiv_2411_17336.isPeriodicEquilibrium_unequalSplitPinned`,
  `isPeriodicEquilibrium_splitPinned`.
- `Papers.arxiv_2411_17336.splitPinnedJacobian`, `unequalSplitPinnedJacobian`,
  `normPeriodicJacobian_splitPinned`, `hasFDerivAt_normPeriodicVectorField_splitPinned`,
  `splitPinned_offDiag_hasDerivAt`.
- `Papers.arxiv_2411_17336.charpoly_splitPinnedJacobian`,
  `roots_charpoly_splitPinnedJacobian`, `splitPinned_withinCluster_stable_iff`,
  `splitPinned_pos_eigenvalue`.
- `Papers.arxiv_2411_17336.charpoly_unequalSplitPinnedJacobian`,
  `roots_charpoly_unequalSplitPinnedPhaseBlock`, `unequalSplitPinned_stability_iff`,
  `unequalSplitPinned_implies_table2_bound`.

## Source correspondence

- `main-v2.tex` Section IV.A.2 (Eqs. (13)–(16), lines 392–427), Section IV.B.2
  (Eqs. (28)–(29), lines 516–532), and Table 2 (`table2`, line 568).

## Formalization Notes

See `ErrataCounterexamples.lean` and `README.md#formalization-notes` for the off-diagonal
coefficient $K/N$ vs
$p K / N$ in `main-v2.tex:405` and the positive equal-cluster inter-cluster eigenvalue
$\frac{1}{2}(-pK + \sqrt{4F^2 + p^2 K^2}) > 0$.
-/

public section

namespace Papers.arxiv_2411_17336

open Matrix Polynomial

/-! ### 1. Two-cluster and equal-cluster split-pinned equilibria -/

/-- Two-cluster split-pinned positions of cluster sizes `m₁, m₂` in `p` spatial dimensions:
cluster 1 at `C d`, cluster 2 at `C d + π`. -/
noncomputable def unequalSplitPinnedPos (m₁ m₂ p : ℕ) (C : Fin p → ℝ) :
    Fin (m₁ + m₂) → Fin p → ℝ :=
  fun i d ↦ Fin.addCases (fun _ ↦ C d) (fun _ ↦ C d + Real.pi) i

/-- Two-cluster split-pinned phases of cluster sizes `m₁, m₂`:
cluster 1 at `0`, cluster 2 at `π`. -/
noncomputable def unequalSplitPinnedPhase (m₁ m₂ : ℕ) : Fin (m₁ + m₂) → ℝ :=
  Fin.addCases (fun _ ↦ 0) (fun _ ↦ Real.pi)

/-- Equal-cluster split-pinned positions (`N = 2m`): first `m` agents at `C d`, remaining `m`
agents at `C d + π` (`main-v2.tex:393, 517`). -/
noncomputable def splitPinnedPos (m p : ℕ) (C : Fin p → ℝ) : Fin (m + m) → Fin p → ℝ :=
  unequalSplitPinnedPos m m p C

/-- Equal-cluster split-pinned phases (`N = 2m`): first `m` agents at `0`, remaining `m` agents at
`π` (`main-v2.tex:393, 517`). -/
noncomputable def splitPinnedPhase (m : ℕ) : Fin (m + m) → ℝ :=
  unequalSplitPinnedPhase m m

theorem unequalSplitPinnedPos_def (m₁ m₂ p : ℕ) (C : Fin p → ℝ) :
    unequalSplitPinnedPos m₁ m₂ p C =
      fun i d ↦ Fin.addCases (fun _ ↦ C d) (fun _ ↦ C d + Real.pi) i := by
  unfold unequalSplitPinnedPos; rfl

theorem unequalSplitPinnedPhase_def (m₁ m₂ : ℕ) :
    unequalSplitPinnedPhase m₁ m₂ = Fin.addCases (fun _ ↦ 0) (fun _ ↦ Real.pi) := by
  unfold unequalSplitPinnedPhase; rfl

theorem splitPinnedPos_def (m p : ℕ) (C : Fin p → ℝ) :
    splitPinnedPos m p C = fun i d ↦ Fin.addCases (fun _ ↦ C d) (fun _ ↦ C d + Real.pi) i := by
  unfold splitPinnedPos; exact unequalSplitPinnedPos_def m m p C

theorem splitPinnedPhase_def (m : ℕ) :
    splitPinnedPhase m = Fin.addCases (fun _ ↦ 0) (fun _ ↦ Real.pi) := by
  unfold splitPinnedPhase; exact unequalSplitPinnedPhase_def m m

private lemma sin_unequalSplitPinnedPhase (m₁ m₂ : ℕ) (i : Fin (m₁ + m₂)) :
    Real.sin (unequalSplitPinnedPhase m₁ m₂ i) = 0 := by
  rw [unequalSplitPinnedPhase_def]
  exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i

private lemma sin_diff_unequalSplitPinnedPhase (m₁ m₂ : ℕ) (j i : Fin (m₁ + m₂)) :
    Real.sin (unequalSplitPinnedPhase m₁ m₂ j - unequalSplitPinnedPhase m₁ m₂ i) = 0 := by
  rw [unequalSplitPinnedPhase_def]
  refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;>
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp

private lemma sin_diff_unequalSplitPinnedPos (m₁ m₂ p : ℕ) (C : Fin p → ℝ)
    (j i : Fin (m₁ + m₂)) (d : Fin p) :
    Real.sin (unequalSplitPinnedPos m₁ m₂ p C j d - unequalSplitPinnedPos m₁ m₂ p C i d) = 0 := by
  rw [unequalSplitPinnedPos_def]
  refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;>
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp

private lemma cos_pos_mul_cos_phase_unequalSplitPinned (m₁ m₂ p : ℕ) (C : Fin p → ℝ)
    (j i : Fin (m₁ + m₂)) (d : Fin p) :
    Real.cos (unequalSplitPinnedPos m₁ m₂ p C j d - unequalSplitPinnedPos m₁ m₂ p C i d) *
        Real.cos (unequalSplitPinnedPhase m₁ m₂ j - unequalSplitPinnedPhase m₁ m₂ i) = 1 := by
  rw [unequalSplitPinnedPos_def, unequalSplitPinnedPhase_def]
  refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;>
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;>
    simp [sub_eq_add_neg]

/-- Any two-cluster split-pinned configuration with cluster sizes `(m₁, m₂)` is an equilibrium of
the normalized periodic-BC model for all `K F : ℝ` and `C : Fin p → ℝ`. -/
theorem isPeriodicEquilibrium_unequalSplitPinned {m₁ m₂ p : ℕ} (K F : ℝ) (C : Fin p → ℝ) :
    IsPeriodicEquilibrium K F
      (unequalSplitPinnedPos m₁ m₂ p C) (unequalSplitPinnedPhase m₁ m₂) := by
  rw [isPeriodicEquilibrium_iff]
  refine ⟨fun i d ↦ ?_, fun i ↦ ?_⟩
  · simp [normPeriodicSpatialRHS_def, sin_diff_unequalSplitPinnedPos]
  · simp [normPeriodicPhaseRHS_def, sin_unequalSplitPinnedPhase, sin_diff_unequalSplitPinnedPhase]

/-- The equal-cluster split-pinned configuration `(splitPinnedPos m p C, splitPinnedPhase m)` is
an equilibrium of the normalized periodic-BC model for all `K F : ℝ` and `C : Fin p → ℝ`. -/
theorem isPeriodicEquilibrium_splitPinned {m p : ℕ} (K F : ℝ) (C : Fin p → ℝ) :
    IsPeriodicEquilibrium K F (splitPinnedPos m p C) (splitPinnedPhase m) :=
  isPeriodicEquilibrium_unequalSplitPinned K F C

/-! ### 2. Jacobians and partial derivatives at split-pinned equilibria -/

/-- Full block-diagonal Jacobian of the $p$-dimensional periodic-BC model at the two-cluster
split-pinned state of cluster sizes `(m₁, m₂)`. -/
noncomputable def unequalSplitPinnedJacobian (p m₁ m₂ : ℕ) (K F : ℝ) :
    Matrix ((Fin p × Fin (m₁ + m₂)) ⊕ Fin (m₁ + m₂))
      ((Fin p × Fin (m₁ + m₂)) ⊕ Fin (m₁ + m₂)) ℝ :=
  let N : ℕ := m₁ + m₂
  let off : ℝ := (p : ℝ) * K / (N : ℝ)
  let diagBase : ℝ := (p : ℝ) * K * (((N - 1 : ℕ) : ℝ) / (N : ℝ))
  let phaseBlock : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ :=
    Matrix.fromBlocks
      (uniformCouplingMatrix m₁ (-F - diagBase) off)
      (off • Matrix.allOnes (Fin m₁) (Fin m₂) ℝ)
      (off • Matrix.allOnes (Fin m₂) (Fin m₁) ℝ)
      (uniformCouplingMatrix m₂ (F - diagBase) off)
  Matrix.fromBlocks
    (spatialBlockDiag p N (pinnedSpatialBlock N)) 0 0
    (phaseBlock.reindex finSumFinEquiv finSumFinEquiv)

/-- Full block-diagonal Jacobian `M_{split pinned}` of the $p$-dimensional periodic-BC model at the
equal-cluster split-pinned state (`MSplitpinned`, Eq. (13), `main-v2.tex:394`). -/
noncomputable def splitPinnedJacobian (p m : ℕ) (K F : ℝ) :
    Matrix ((Fin p × Fin (m + m)) ⊕ Fin (m + m))
      ((Fin p × Fin (m + m)) ⊕ Fin (m + m)) ℝ :=
  Matrix.fromBlocks
    (spatialBlockDiag p (m + m) (pinnedSpatialBlock (m + m)))
    0 0
    ((splitPinnedPhaseBlock p m K F).reindex finSumFinEquiv finSumFinEquiv)

theorem unequalSplitPinnedJacobian_def (p m₁ m₂ : ℕ) (K F : ℝ) :
    unequalSplitPinnedJacobian p m₁ m₂ K F =
      Matrix.fromBlocks
        (spatialBlockDiag p (m₁ + m₂) (pinnedSpatialBlock (m₁ + m₂))) 0 0
        ((Matrix.fromBlocks
          (uniformCouplingMatrix m₁
            (-F - (p : ℝ) * K * (((m₁ + m₂ - 1 : ℕ) : ℝ) / ((m₁ + m₂ : ℕ) : ℝ)))
            ((p : ℝ) * K / ((m₁ + m₂ : ℕ) : ℝ)))
          (((p : ℝ) * K / ((m₁ + m₂ : ℕ) : ℝ)) • Matrix.allOnes (Fin m₁) (Fin m₂) ℝ)
          (((p : ℝ) * K / ((m₁ + m₂ : ℕ) : ℝ)) • Matrix.allOnes (Fin m₂) (Fin m₁) ℝ)
          (uniformCouplingMatrix m₂
            (F - (p : ℝ) * K * (((m₁ + m₂ - 1 : ℕ) : ℝ) / ((m₁ + m₂ : ℕ) : ℝ)))
            ((p : ℝ) * K / ((m₁ + m₂ : ℕ) : ℝ)))).reindex
          finSumFinEquiv finSumFinEquiv) := by
  unfold unequalSplitPinnedJacobian; rfl

theorem splitPinnedJacobian_def (p m : ℕ) (K F : ℝ) :
    splitPinnedJacobian p m K F =
      Matrix.fromBlocks
        (spatialBlockDiag p (m + m) (pinnedSpatialBlock (m + m)))
        0 0
        ((splitPinnedPhaseBlock p m K F).reindex finSumFinEquiv finSumFinEquiv) := by
  unfold splitPinnedJacobian; rfl

theorem unequalSplitPinnedJacobian_self (p m : ℕ) (K F : ℝ) :
    unequalSplitPinnedJacobian p m m K F = splitPinnedJacobian p m K F := by
  rw [unequalSplitPinnedJacobian_def, splitPinnedJacobian_def, splitPinnedPhaseBlock_def,
    twoClusterCouplingMatrix_def]

private lemma reindex_unequalSplitPhase_apply (p m₁ m₂ : ℕ) (K F : ℝ) (i k : Fin (m₁ + m₂)) :
    ((Matrix.fromBlocks
        (uniformCouplingMatrix m₁
          (-F - (p : ℝ) * K * (((m₁ + m₂ - 1 : ℕ) : ℝ) / ((m₁ + m₂ : ℕ) : ℝ)))
          ((p : ℝ) * K / ((m₁ + m₂ : ℕ) : ℝ)))
        (((p : ℝ) * K / ((m₁ + m₂ : ℕ) : ℝ)) • Matrix.allOnes (Fin m₁) (Fin m₂) ℝ)
        (((p : ℝ) * K / ((m₁ + m₂ : ℕ) : ℝ)) • Matrix.allOnes (Fin m₂) (Fin m₁) ℝ)
        (uniformCouplingMatrix m₂
          (F - (p : ℝ) * K * (((m₁ + m₂ - 1 : ℕ) : ℝ) / ((m₁ + m₂ : ℕ) : ℝ)))
          ((p : ℝ) * K / ((m₁ + m₂ : ℕ) : ℝ)))).reindex
        finSumFinEquiv finSumFinEquiv) i k =
      if i = k then
        -F * Real.cos (unequalSplitPinnedPhase m₁ m₂ i) -
          (p : ℝ) * K * (((m₁ + m₂ - 1 : ℕ) : ℝ) / ((m₁ + m₂ : ℕ) : ℝ))
      else (p : ℝ) * K / ((m₁ + m₂ : ℕ) : ℝ) := by
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  obtain ⟨si, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨sk, rfl⟩ := finSumFinEquiv.surjective k
  simp only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
  rcases si with i₁ | i₂ <;> rcases sk with k₁ | k₂
  · simp only [Matrix.fromBlocks_apply₁₁, uniformCouplingMatrix_apply,
      unequalSplitPinnedPhase_def, finSumFinEquiv_apply_left, Fin.addCases_left, Real.cos_zero,
      mul_one, Sum.inl.injEq]
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.allOnes_apply, smul_eq_mul,
      mul_one, reduceCtorEq, ↓reduceIte]
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.allOnes_apply, smul_eq_mul,
      mul_one, reduceCtorEq, ↓reduceIte]
  · simp only [Matrix.fromBlocks_apply₂₂, uniformCouplingMatrix_apply,
      unequalSplitPinnedPhase_def, finSumFinEquiv_apply_right, Fin.addCases_right, Real.cos_pi,
      mul_neg, mul_one, neg_neg, Sum.inr.injEq]

/-- Exact equality between `normPeriodicJacobian` at the two-cluster split-pinned state and
`unequalSplitPinnedJacobian p m₁ m₂ K F`. -/
theorem normPeriodicJacobian_unequalSplitPinned (p m₁ m₂ : ℕ) (K F : ℝ) (C : Fin p → ℝ) :
    normPeriodicJacobian p (m₁ + m₂) K F
        (unequalSplitPinnedPos m₁ m₂ p C) (unequalSplitPinnedPhase m₁ m₂) =
      unequalSplitPinnedJacobian p m₁ m₂ K F := by
  ext a b
  rcases a with ⟨d, i⟩ | i <;> rcases b with ⟨e, k⟩ | k
  · simp only [normPeriodicJacobian_def, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
      cos_pos_mul_cos_phase_unequalSplitPinned, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, unequalSplitPinnedJacobian_def, spatialBlockDiag_apply,
      pinnedSpatialBlock_apply]
    split_ifs with hd hik
    · ring
    · rw [mul_assoc, cos_pos_mul_cos_phase_unequalSplitPinned, mul_one]
    · rfl
  · simp [normPeriodicJacobian_def, unequalSplitPinnedJacobian_def,
      sin_diff_unequalSplitPinnedPos, sin_diff_unequalSplitPinnedPhase]
  · simp [normPeriodicJacobian_def, unequalSplitPinnedJacobian_def,
      sin_diff_unequalSplitPinnedPos, sin_diff_unequalSplitPinnedPhase]
  · simp only [normPeriodicJacobian_def, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
      unequalSplitPinnedJacobian_def]
    rw [reindex_unequalSplitPhase_apply]
    have hprod :
        ∀ j : Fin (m₁ + m₂),
          Real.cos (unequalSplitPinnedPhase m₁ m₂ j - unequalSplitPinnedPhase m₁ m₂ i) *
            ∑ d : Fin p,
              Real.cos (unequalSplitPinnedPos m₁ m₂ p C j d -
                unequalSplitPinnedPos m₁ m₂ p C i d) = (p : ℝ) := fun j ↦ by
      rw [Finset.mul_sum]
      have hterm : ∀ d : Fin p,
          Real.cos (unequalSplitPinnedPhase m₁ m₂ j - unequalSplitPinnedPhase m₁ m₂ i) *
            Real.cos (unequalSplitPinnedPos m₁ m₂ p C j d -
              unequalSplitPinnedPos m₁ m₂ p C i d) = 1 := fun d ↦ by
        rw [mul_comm]; exact cos_pos_mul_cos_phase_unequalSplitPinned m₁ m₂ p C j i d
      simp [hterm]
    simp_rw [mul_assoc (K / _), hprod]
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    split_ifs <;> ring

/-- Exact equality between `normPeriodicJacobian` at the equal-cluster split-pinned state and
`splitPinnedJacobian p m K F`. -/
theorem normPeriodicJacobian_splitPinned (p m : ℕ) (K F : ℝ) (C : Fin p → ℝ) :
    normPeriodicJacobian p (m + m) K F (splitPinnedPos m p C) (splitPinnedPhase m) =
      splitPinnedJacobian p m K F := by
  simpa [splitPinnedPos, splitPinnedPhase, unequalSplitPinnedJacobian_self] using
    normPeriodicJacobian_unequalSplitPinned p m m K F C

/-- Total Fréchet derivative (`HasFDerivAt`) of `normPeriodicVectorField` at the equal-cluster
split-pinned state equals `splitPinnedJacobian p m K F`. -/
theorem hasFDerivAt_normPeriodicVectorField_splitPinned (p m : ℕ) (K F : ℝ) (C : Fin p → ℝ) :
    HasFDerivAt (normPeriodicVectorField p (m + m) K F)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (splitPinnedJacobian p m K F)))
      (packState (splitPinnedPos m p C) (splitPinnedPhase m)) := by
  have h := hasFDerivAt_normPeriodicVectorField p (m + m) K F
    (packState (splitPinnedPos m p C) (splitPinnedPhase m))
  simpa [stateSpatial_packState, statePhase_packState, normPeriodicJacobian_splitPinned] using h

/-- Exact spatial-wrt-spatial partial derivative (`HasDerivAt`) at the equal-cluster split-pinned
state (`pinnedSpatialBlock (m + m)` along matching coordinates, `0` across coordinates). -/
theorem hasDerivAt_normPeriodicSpatialRHS_spatial_splitPinned {p m : ℕ} (K F : ℝ)
    (C : Fin p → ℝ) (i k : Fin (m + m)) (d e : Fin p) :
    HasDerivAt
      (fun s : ℝ ↦
        normPeriodicSpatialRHS
          (Function.update (splitPinnedPos m p C) k
            (Function.update (splitPinnedPos m p C k) e s))
          (splitPinnedPhase m) i d)
      (if d = e then pinnedSpatialBlock (m + m) i k else 0) (splitPinnedPos m p C k e) := by
  simpa [normPeriodicJacobian_splitPinned, splitPinnedJacobian_def] using
    hasDerivAt_normPeriodicSpatialRHS_spatial K F (splitPinnedPos m p C) (splitPinnedPhase m) i k
      d e

/-- Exact spatial-wrt-phase partial derivative (`HasDerivAt`) at the equal-cluster split-pinned
state (vanishes). -/
theorem hasDerivAt_normPeriodicSpatialRHS_phase_splitPinned {p m : ℕ} (K F : ℝ)
    (C : Fin p → ℝ) (i k : Fin (m + m)) (d : Fin p) :
    HasDerivAt
      (fun s : ℝ ↦
        normPeriodicSpatialRHS (splitPinnedPos m p C) (Function.update (splitPinnedPhase m) k s) i
          d)
      0 (splitPinnedPhase m k) := by
  simpa [normPeriodicJacobian_splitPinned, splitPinnedJacobian_def] using
    hasDerivAt_normPeriodicSpatialRHS_phase K F (splitPinnedPos m p C) (splitPinnedPhase m) i k d

/-- Exact phase-wrt-spatial partial derivative (`HasDerivAt`) at the equal-cluster split-pinned
state (vanishes). -/
theorem hasDerivAt_normPeriodicPhaseRHS_spatial_splitPinned {p m : ℕ} (K F : ℝ)
    (C : Fin p → ℝ) (i k : Fin (m + m)) (e : Fin p) :
    HasDerivAt
      (fun s : ℝ ↦
        normPeriodicPhaseRHS K F
          (Function.update (splitPinnedPos m p C) k
            (Function.update (splitPinnedPos m p C k) e s))
          (splitPinnedPhase m) i)
      0 (splitPinnedPos m p C k e) := by
  simpa [normPeriodicJacobian_splitPinned, splitPinnedJacobian_def] using
    hasDerivAt_normPeriodicPhaseRHS_spatial K F (splitPinnedPos m p C) (splitPinnedPhase m) i k e

/-- Exact phase-wrt-phase partial derivative (`HasDerivAt`) at the equal-cluster split-pinned
state, matching `splitPinnedPhaseBlock p m K F` from `BlockSpectra`. -/
theorem hasDerivAt_normPeriodicPhaseRHS_phase_splitPinned {p m : ℕ} (K F : ℝ)
    (C : Fin p → ℝ) (i k : Fin (m + m)) :
    HasDerivAt
      (fun s : ℝ ↦
        normPeriodicPhaseRHS K F (splitPinnedPos m p C) (Function.update (splitPinnedPhase m) k s)
          i)
      (splitPinnedPhaseBlock p m K F (finSumFinEquiv.symm i) (finSumFinEquiv.symm k))
      (splitPinnedPhase m k) := by
  simpa [normPeriodicJacobian_splitPinned, splitPinnedJacobian_def] using
    hasDerivAt_normPeriodicPhaseRHS_phase K F (splitPinnedPos m p C) (splitPinnedPhase m) i k

/-- Explicit verification that for distinct agents `i ≠ k`, the split-pinned phase-wrt-phase
partial derivative equals `(p : ℝ) * K / ((m + m : ℕ) : ℝ)` (i.e. `p * K / (2m)`, matching
`2K / N` in 2D and `3K / N` in 3D, correcting the `K / N` typo in `main-v2.tex:405`). -/
theorem splitPinned_offDiag_hasDerivAt {p m : ℕ} (K F : ℝ) (C : Fin p → ℝ)
    {i k : Fin (m + m)} (hik : i ≠ k) :
    HasDerivAt
      (fun s : ℝ ↦
        normPeriodicPhaseRHS K F (splitPinnedPos m p C) (Function.update (splitPinnedPhase m) k s)
          i)
      ((p : ℝ) * K / ((m + m : ℕ) : ℝ)) (splitPinnedPhase m k) := by
  have h := hasDerivAt_normPeriodicPhaseRHS_phase_splitPinned K F C i k
  have hentry :
      splitPinnedPhaseBlock p m K F (finSumFinEquiv.symm i) (finSumFinEquiv.symm k) =
        (p : ℝ) * K / ((m + m : ℕ) : ℝ) := by
    have hne : finSumFinEquiv.symm i ≠ finSumFinEquiv.symm k :=
      fun heq ↦ hik (finSumFinEquiv.symm.injective heq)
    cases hsi : finSumFinEquiv.symm i with
    | inl i₁ =>
      cases hsk : finSumFinEquiv.symm k with
      | inl k₁ =>
        have hik₁ : i₁ ≠ k₁ := fun h0 ↦ hne (by rw [hsi, hsk, h0])
        rw [splitPinnedPhaseBlock_apply_inl_inl, ite_eq_right_iff.mpr fun h ↦ absurd h hik₁]
      | inr k₂ => rw [splitPinnedPhaseBlock_apply_inl_inr]
    | inr i₂ =>
      cases hsk : finSumFinEquiv.symm k with
      | inl k₁ => rw [splitPinnedPhaseBlock_apply_inr_inl]
      | inr k₂ =>
        have hik₂ : i₂ ≠ k₂ := fun h0 ↦ hne (by rw [hsi, hsk, h0])
        rw [splitPinnedPhaseBlock_apply_inr_inr, ite_eq_right_iff.mpr fun h ↦ absurd h hik₂]
  rwa [hentry] at h

/-! ### 3. Equal-cluster split-pinned spectrum, stability boundary, and unstable mode -/

private lemma quadratic_factor_of_discrim_nonneg {b c : ℝ} (hΔ : 0 ≤ b ^ 2 - 4 * c) :
    Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c =
      (Polynomial.X - Polynomial.C ((-b + Real.sqrt (b ^ 2 - 4 * c)) / 2)) *
        (Polynomial.X - Polynomial.C ((-b - Real.sqrt (b ^ 2 - 4 * c)) / 2)) := by
  set s : ℝ := Real.sqrt (b ^ 2 - 4 * c)
  set r₁ : ℝ := (-b + s) / 2
  set r₂ : ℝ := (-b - s) / 2
  have hs_sq : s ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hΔ
  have hsum : r₁ + r₂ = -b := by simp only [r₁, r₂]; ring
  have hprod : r₁ * r₂ = c := by
    calc r₁ * r₂ = ((-b) ^ 2 - s ^ 2) / 4 := by simp only [r₁, r₂]; ring
      _ = c := by rw [hs_sq]; ring
  calc
    Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
        = Polynomial.X ^ 2 - Polynomial.C (r₁ + r₂) * Polynomial.X + Polynomial.C (r₁ * r₂) := by
          rw [hsum, hprod, map_neg]; ring
    _ = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
          simp only [map_add, map_mul]; ring

private lemma roots_quadratic_of_discrim_nonneg {b c : ℝ} (hΔ : 0 ≤ b ^ 2 - 4 * c) :
    (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).roots =
      {(-b + Real.sqrt (b ^ 2 - 4 * c)) / 2, (-b - Real.sqrt (b ^ 2 - 4 * c)) / 2} := by
  set r₁ : ℝ := (-b + Real.sqrt (b ^ 2 - 4 * c)) / 2
  set r₂ : ℝ := (-b - Real.sqrt (b ^ 2 - 4 * c)) / 2
  rw [quadratic_factor_of_discrim_nonneg hΔ,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero r₁)
      (Polynomial.X_sub_C_ne_zero r₂)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Multiset.singleton_add]
  rfl

private lemma monic_quadratic_ne_zero (b c : ℝ) :
    Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c ≠ 0 := by
  intro h0
  have h2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) h0
  simp at h2

/-- Exact eigenvalue root multiset of `splitPinnedPhaseBlock p m K F` for `m > 0` (`N = 2m`). -/
theorem roots_charpoly_splitPinnedPhaseBlock (p : ℕ) {m : ℕ} (hm : 0 < m) (K F : ℝ) :
    (splitPinnedPhaseBlock p m K F).charpoly.roots =
      Multiset.replicate (m - 1) (-(F + (p : ℝ) * K)) +
        Multiset.replicate (m - 1) (F - (p : ℝ) * K) +
        {(-(p : ℝ) * K + Real.sqrt (4 * F ^ 2 + ((p : ℝ) * K) ^ 2)) / 2,
         (-(p : ℝ) * K - Real.sqrt (4 * F ^ 2 + ((p : ℝ) * K) ^ 2)) / 2} := by
  have hΔ : 0 ≤ ((p : ℝ) * K) ^ 2 - 4 * (-(F ^ 2)) := by
    have : ((p : ℝ) * K) ^ 2 - 4 * (-(F ^ 2)) = 4 * F ^ 2 + ((p : ℝ) * K) ^ 2 := by ring
    rw [this]; positivity
  have hQ_ne : Polynomial.X ^ 2 + Polynomial.C ((p : ℝ) * K) * Polynomial.X -
      Polynomial.C (F ^ 2) ≠ 0 := by
    rw [sub_eq_add_neg, ← map_neg]
    exact monic_quadratic_ne_zero ((p : ℝ) * K) (-(F ^ 2))
  have hW1_ne : (Polynomial.X + Polynomial.C (F + (p : ℝ) * K)) ^ (m - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_add_C_ne_zero _)
  have hW2_ne : (Polynomial.X - Polynomial.C (F - (p : ℝ) * K)) ^ (m - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hqr := roots_quadratic_of_discrim_nonneg hΔ
  have hΔeq : ((p : ℝ) * K) ^ 2 - 4 * (-(F ^ 2)) = 4 * F ^ 2 + ((p : ℝ) * K) ^ 2 := by ring
  rw [map_neg, ← sub_eq_add_neg, hΔeq] at hqr
  rw [charpoly_splitPinnedPhaseBlock p hm K F,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hQ_ne hW1_ne) hW2_ne),
    Polynomial.roots_mul (mul_ne_zero hQ_ne hW1_ne), hqr,
    Polynomial.roots_pow, Polynomial.roots_X_add_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C]
  simp only [Multiset.nsmul_singleton, neg_mul]
  ac_rfl

/-- Characteristic polynomial of `splitPinnedJacobian p m K F` for `m > 0` (`N = 2m`). -/
theorem charpoly_splitPinnedJacobian (p : ℕ) {m : ℕ} (hm : 0 < m) (K F : ℝ) :
    (splitPinnedJacobian p m K F).charpoly =
      (Polynomial.X * (Polynomial.X + 1) ^ (m + m - 1)) ^ p *
        ((Polynomial.X ^ 2 + Polynomial.C ((p : ℝ) * K) * Polynomial.X - Polynomial.C (F ^ 2)) *
          (Polynomial.X + Polynomial.C (F + (p : ℝ) * K)) ^ (m - 1) *
          (Polynomial.X - Polynomial.C (F - (p : ℝ) * K)) ^ (m - 1)) := by
  have hN : 0 < m + m := by omega
  rw [splitPinnedJacobian_def, Matrix.charpoly_fromBlocks_zero₁₂, charpoly_spatialBlockDiag,
    charpoly_pinnedSpatialBlock hN, Matrix.charpoly_reindex,
    charpoly_splitPinnedPhaseBlock p hm K F]

/-- Exact eigenvalue root multiset of `splitPinnedJacobian p m K F` for `m > 0` (`N = 2m`). -/
theorem roots_charpoly_splitPinnedJacobian (p : ℕ) {m : ℕ} (hm : 0 < m) (K F : ℝ) :
    (splitPinnedJacobian p m K F).charpoly.roots =
      Multiset.replicate p 0 + Multiset.replicate (p * (m + m - 1)) (-1) +
        Multiset.replicate (m - 1) (-(F + (p : ℝ) * K)) +
        Multiset.replicate (m - 1) (F - (p : ℝ) * K) +
        {(-(p : ℝ) * K + Real.sqrt (4 * F ^ 2 + ((p : ℝ) * K) ^ 2)) / 2,
         (-(p : ℝ) * K - Real.sqrt (4 * F ^ 2 + ((p : ℝ) * K) ^ 2)) / 2} := by
  have hN : 0 < m + m := by omega
  have hS_ne : (spatialBlockDiag p (m + m) (pinnedSpatialBlock (m + m))).charpoly ≠ 0 := by
    rw [charpoly_spatialBlockDiag, charpoly_pinnedSpatialBlock hN]
    exact pow_ne_zero _ (mul_ne_zero Polynomial.X_ne_zero
      (pow_ne_zero _ (by simpa only [← map_one Polynomial.C] using Polynomial.X_add_C_ne_zero 1)))
  have hP_ne : (splitPinnedPhaseBlock p m K F).charpoly ≠ 0 := by
    rw [charpoly_splitPinnedPhaseBlock p hm K F]
    have hq_ne : Polynomial.X ^ 2 + Polynomial.C ((p : ℝ) * K) * Polynomial.X -
        Polynomial.C (F ^ 2) ≠ 0 := by
      rw [sub_eq_add_neg, ← map_neg]
      exact monic_quadratic_ne_zero ((p : ℝ) * K) (-(F ^ 2))
    exact mul_ne_zero (mul_ne_zero hq_ne (pow_ne_zero _ (Polynomial.X_add_C_ne_zero _)))
      (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
  rw [splitPinnedJacobian_def, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_reindex,
    Polynomial.roots_mul (mul_ne_zero hS_ne hP_ne), roots_charpoly_spatialBlockDiag_pinned p hN,
    roots_charpoly_splitPinnedPhaseBlock p hm K F]
  simp only [add_assoc]

/-- Within-cluster phase stability condition (`Eqs. (16), (29), table2`): for `2 ≤ m` and
`0 < F`, every eigenvalue of `splitPinnedPhaseBlock p m K F` other than the single positive
inter-cluster root `(-pK + √(4F² + p²K²)) / 2` is strictly negative iff `F < (p : ℝ) * K`. -/
theorem splitPinned_withinCluster_stable_iff (p : ℕ) {m : ℕ} (hm : 2 ≤ m) {K F : ℝ}
    (hF : 0 < F) :
    (∀ μ ∈ (splitPinnedPhaseBlock p m K F).charpoly.roots.erase
        ((-(p : ℝ) * K + Real.sqrt (4 * F ^ 2 + ((p : ℝ) * K) ^ 2)) / 2), μ < 0) ↔
      F < (p : ℝ) * K := by
  have hm_pos : 0 < m := by omega
  have hm1 : m - 1 ≠ 0 := by omega
  let s : ℝ := Real.sqrt (4 * F ^ 2 + ((p : ℝ) * K) ^ 2)
  let r₁ : ℝ := (-(p : ℝ) * K + s) / 2
  let r₂ : ℝ := (-(p : ℝ) * K - s) / 2
  have hsqrt : |((p : ℝ) * K)| < s := by
    dsimp [s]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_left _ (by positivity))
  have hr2_neg : r₂ < 0 := by
    dsimp [r₂]
    linarith [neg_le_abs ((p : ℝ) * K)]
  have herase :
      (splitPinnedPhaseBlock p m K F).charpoly.roots.erase r₁ =
        Multiset.replicate (m - 1) (-(F + (p : ℝ) * K)) +
          Multiset.replicate (m - 1) (F - (p : ℝ) * K) + {r₂} := by
    rw [roots_charpoly_splitPinnedPhaseBlock p hm_pos K F]
    change (Multiset.replicate (m - 1) (-(F + (p : ℝ) * K)) +
        Multiset.replicate (m - 1) (F - (p : ℝ) * K) + (r₁ ::ₘ {r₂})).erase r₁ = _
    rw [Multiset.erase_add_right_pos _ (Multiset.mem_cons_self _ _), Multiset.erase_cons_head]
  rw [herase]
  constructor
  · intro hneg
    have hmem : F - (p : ℝ) * K ∈
        Multiset.replicate (m - 1) (-(F + (p : ℝ) * K)) +
          Multiset.replicate (m - 1) (F - (p : ℝ) * K) + {r₂} := by
      simp [Multiset.mem_replicate, hm1]
    linarith [hneg _ hmem]
  · intro hlt μ hμ
    simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton] at hμ
    rcases hμ with (⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl <;> linarith

/-- **Unstable inter-cluster mode for equal-cluster split-pinned states**: for any `p : ℕ`,
`0 < m`, `K : ℝ`, and `F ≠ 0`, the larger quadratic root `(-pK + √(4F² + p²K²)) / 2` is strictly
positive and lies in `(splitPinnedJacobian p m K F).charpoly.roots`. -/
theorem splitPinned_pos_eigenvalue (p : ℕ) {m : ℕ} (hm : 0 < m) (K : ℝ) {F : ℝ} (hF : F ≠ 0) :
    0 < (-(p : ℝ) * K + Real.sqrt (4 * F ^ 2 + ((p : ℝ) * K) ^ 2)) / 2 ∧
      (-(p : ℝ) * K + Real.sqrt (4 * F ^ 2 + ((p : ℝ) * K) ^ 2)) / 2 ∈
        (splitPinnedJacobian p m K F).charpoly.roots := by
  have hF2 : 0 < 4 * F ^ 2 := by positivity
  have hsqrt : |((p : ℝ) * K)| < Real.sqrt (4 * F ^ 2 + ((p : ℝ) * K) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  refine ⟨by linarith [le_abs_self ((p : ℝ) * K)], ?_⟩
  rw [roots_charpoly_splitPinnedJacobian p hm K F]
  simp

/-! #### 1D, 2D, and 3D equal-cluster split-pinned corollaries (`Eqs. (13)–(16)`, `(28)–(29)`) -/

theorem roots_charpoly_splitPinnedJacobian_1D {m : ℕ} (hm : 0 < m) (K F : ℝ) :
    (splitPinnedJacobian 1 m K F).charpoly.roots =
      {0} + Multiset.replicate (m + m - 1) (-1) +
        Multiset.replicate (m - 1) (-(F + K)) +
        Multiset.replicate (m - 1) (F - K) +
        {(-K + Real.sqrt (4 * F ^ 2 + K ^ 2)) / 2,
         (-K - Real.sqrt (4 * F ^ 2 + K ^ 2)) / 2} := by
  simpa using roots_charpoly_splitPinnedJacobian 1 hm K F

theorem roots_charpoly_splitPinnedJacobian_2D {m : ℕ} (hm : 0 < m) (K F : ℝ) :
    (splitPinnedJacobian 2 m K F).charpoly.roots =
      Multiset.replicate 2 0 + Multiset.replicate (2 * (m + m - 1)) (-1) +
        Multiset.replicate (m - 1) (-(F + 2 * K)) +
        Multiset.replicate (m - 1) (F - 2 * K) +
        {(-2 * K + Real.sqrt (4 * F ^ 2 + (2 * K) ^ 2)) / 2,
         (-2 * K - Real.sqrt (4 * F ^ 2 + (2 * K) ^ 2)) / 2} := by
  simpa [neg_mul] using roots_charpoly_splitPinnedJacobian 2 hm K F

theorem roots_charpoly_splitPinnedJacobian_3D {m : ℕ} (hm : 0 < m) (K F : ℝ) :
    (splitPinnedJacobian 3 m K F).charpoly.roots =
      Multiset.replicate 3 0 + Multiset.replicate (3 * (m + m - 1)) (-1) +
        Multiset.replicate (m - 1) (-(F + 3 * K)) +
        Multiset.replicate (m - 1) (F - 3 * K) +
        {(-3 * K + Real.sqrt (4 * F ^ 2 + (3 * K) ^ 2)) / 2,
         (-3 * K - Real.sqrt (4 * F ^ 2 + (3 * K) ^ 2)) / 2} := by
  simpa [neg_mul] using roots_charpoly_splitPinnedJacobian 3 hm K F

theorem splitPinned_withinCluster_stable_iff_1D {m : ℕ} (hm : 2 ≤ m) {K F : ℝ} (hF : 0 < F) :
    (∀ μ ∈ (splitPinnedPhaseBlock 1 m K F).charpoly.roots.erase
        ((-K + Real.sqrt (4 * F ^ 2 + K ^ 2)) / 2), μ < 0) ↔ F < K := by
  simpa using splitPinned_withinCluster_stable_iff 1 hm hF

theorem splitPinned_withinCluster_stable_iff_2D {m : ℕ} (hm : 2 ≤ m) {K F : ℝ} (hF : 0 < F) :
    (∀ μ ∈ (splitPinnedPhaseBlock 2 m K F).charpoly.roots.erase
        ((-2 * K + Real.sqrt (4 * F ^ 2 + (2 * K) ^ 2)) / 2), μ < 0) ↔ F < 2 * K := by
  simpa [neg_mul] using splitPinned_withinCluster_stable_iff 2 hm hF

theorem splitPinned_withinCluster_stable_iff_3D {m : ℕ} (hm : 2 ≤ m) {K F : ℝ} (hF : 0 < F) :
    (∀ μ ∈ (splitPinnedPhaseBlock 3 m K F).charpoly.roots.erase
        ((-3 * K + Real.sqrt (4 * F ^ 2 + (3 * K) ^ 2)) / 2), μ < 0) ↔ F < 3 * K := by
  simpa [neg_mul] using splitPinned_withinCluster_stable_iff 3 hm hF

/-! ### 4. General unequal-cluster split-pinned spectrum and exact stability boundary -/

private lemma unequalSplit_rowSums (p : ℕ) {m₁ m₂ : ℕ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (K F : ℝ) :
    let N : ℕ := m₁ + m₂
    let off : ℝ := (p : ℝ) * K / (N : ℝ)
    let diagBase : ℝ := (p : ℝ) * K * (((N - 1 : ℕ) : ℝ) / (N : ℝ))
    (-F - diagBase + ((m₁ - 1 : ℕ) : ℝ) * off =
        -F - (p : ℝ) * K * ((m₂ : ℝ) / ((m₁ + m₂ : ℕ) : ℝ))) ∧
      (F - diagBase + ((m₂ - 1 : ℕ) : ℝ) * off =
        F - (p : ℝ) * K * ((m₁ : ℝ) / ((m₁ + m₂ : ℕ) : ℝ))) ∧
      (-F - diagBase - off = -(F + (p : ℝ) * K)) ∧
      (F - diagBase - off = F - (p : ℝ) * K) := by
  have hN_ne : ((m₁ + m₂ : ℕ) : ℝ) ≠ 0 := by positivity
  have hcastN1 : ((m₁ + m₂ - 1 : ℕ) : ℝ) = (m₁ : ℝ) + (m₂ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m₁ + m₂), Nat.cast_add, Nat.cast_one]
  have hcastm1 : ((m₁ - 1 : ℕ) : ℝ) = (m₁ : ℝ) - 1 := by rw [Nat.cast_sub hm₁, Nat.cast_one]
  have hcastm2 : ((m₂ - 1 : ℕ) : ℝ) = (m₂ : ℝ) - 1 := by rw [Nat.cast_sub hm₂, Nat.cast_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcastN1, hcastm1]; field_simp [hN_ne]; rw [Nat.cast_add]; ring
  · rw [hcastN1, hcastm2]; field_simp [hN_ne]; rw [Nat.cast_add]; ring
  · rw [hcastN1]; field_simp [hN_ne]; rw [Nat.cast_add]; ring
  · rw [hcastN1]; field_simp [hN_ne]; rw [Nat.cast_add]; ring

/-- Exact characteristic polynomial of `unequalSplitPinnedJacobian p m₁ m₂ K F` (`m₁, m₂ > 0`). -/
theorem charpoly_unequalSplitPinnedJacobian (p : ℕ) {m₁ m₂ : ℕ} (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (K F : ℝ) :
    (unequalSplitPinnedJacobian p m₁ m₂ K F).charpoly =
      (Polynomial.X * (Polynomial.X + 1) ^ (m₁ + m₂ - 1)) ^ p *
        (unequalSplitPinnedPhaseBlock p m₁ m₂ K F).charpoly := by
  let _ : Nonempty (Fin m₁) := Fin.pos_iff_nonempty.mp hm₁
  let _ : Nonempty (Fin m₂) := Fin.pos_iff_nonempty.mp hm₂
  have hN : 0 < m₁ + m₂ := by omega
  have hN_ne : ((m₁ + m₂ : ℕ) : ℝ) ≠ 0 := by positivity
  obtain ⟨hr1, hr2, hd1, hd2⟩ := unequalSplit_rowSums p hm₁ hm₂ K F
  rw [unequalSplitPinnedJacobian_def]
  rw [Matrix.charpoly_fromBlocks_zero₁₂, charpoly_spatialBlockDiag,
    charpoly_pinnedSpatialBlock hN, Matrix.charpoly_reindex]
  congr 1
  set off : ℝ := (p : ℝ) * K / ((m₁ + m₂ : ℕ) : ℝ)
  set diagBase : ℝ := (p : ℝ) * K * (((m₁ + m₂ - 1 : ℕ) : ℝ) / ((m₁ + m₂ : ℕ) : ℝ))
  have hblock := Matrix.IsSymm.charpoly_fromBlocks_smul_allOnes
    (isSymm_uniformCouplingMatrix m₁ (-F - diagBase) off)
    (isSymm_uniformCouplingMatrix m₂ (F - diagBase) off)
    (hasConstRowSum_uniformCouplingMatrix hm₁ (-F - diagBase) off)
    (hasConstRowSum_uniformCouplingMatrix hm₂ (F - diagBase) off)
    off off (charpoly_uniformCouplingMatrix hm₁ (-F - diagBase) off)
    (charpoly_uniformCouplingMatrix hm₂ (F - diagBase) off)
  simp only [Fintype.card_fin] at hblock
  rw [hblock, hr1, hr2, hd1, hd2]
  have halpha : 2 * ((m₁ : ℝ) / ((m₁ + m₂ : ℕ) : ℝ)) - 1 =
      ((m₁ : ℝ) - (m₂ : ℝ)) / ((m₁ + m₂ : ℕ) : ℝ) := by
    field_simp [hN_ne]; rw [Nat.cast_add]; ring
  rw [charpoly_unequalSplitPinnedPhaseBlock p hm₁ hm₂ K F,
    charpoly_unequalSplitPinnedQuotient, halpha]
  set r₁ : ℝ := -F - (p : ℝ) * K * ((m₂ : ℝ) / ((m₁ + m₂ : ℕ) : ℝ))
  set r₂ : ℝ := F - (p : ℝ) * K * ((m₁ : ℝ) / ((m₁ + m₂ : ℕ) : ℝ))
  have hsum : r₁ + r₂ = -((p : ℝ) * K) := by
    simp only [r₁, r₂]; field_simp [hN_ne]; rw [Nat.cast_add]; ring
  have hprod : r₁ * r₂ - off * off * (m₁ : ℝ) * (m₂ : ℝ) =
      F * ((p : ℝ) * K * (((m₁ : ℝ) - (m₂ : ℝ)) / ((m₁ + m₂ : ℕ) : ℝ)) - F) := by
    simp only [r₁, r₂, off]; field_simp [hN_ne]; rw [Nat.cast_add]; ring
  have hquad :
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) -
          Polynomial.C (off * off * (m₁ : ℝ) * (m₂ : ℝ)) =
        Polynomial.X ^ 2 + Polynomial.C ((p : ℝ) * K) * Polynomial.X +
          Polynomial.C (F * ((p : ℝ) * K * (((m₁ : ℝ) - (m₂ : ℝ)) / ((m₁ + m₂ : ℕ) : ℝ)) - F)) := by
    calc
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) -
            Polynomial.C (off * off * (m₁ : ℝ) * (m₂ : ℝ))
          = Polynomial.X ^ 2 - Polynomial.C (r₁ + r₂) * Polynomial.X +
              Polynomial.C (r₁ * r₂ - off * off * (m₁ : ℝ) * (m₂ : ℝ)) := by
            simp only [map_add, map_sub, map_mul]; ring
      _ = Polynomial.X ^ 2 + Polynomial.C ((p : ℝ) * K) * Polynomial.X +
            Polynomial.C
              (F * ((p : ℝ) * K * (((m₁ : ℝ) - (m₂ : ℝ)) / ((m₁ + m₂ : ℕ) : ℝ)) - F)) := by
            rw [hsum, hprod, map_neg]; ring
  rw [hquad]
  simp only [map_neg, sub_neg_eq_add]

private lemma unequalSplit_discrim_nonneg (p m₁ m₂ : ℕ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (K F : ℝ) :
    0 ≤ ((p : ℝ) * K) ^ 2 -
      4 * (F * ((p : ℝ) * K * (((m₁ : ℝ) - (m₂ : ℝ)) / ((m₁ + m₂ : ℕ) : ℝ)) - F)) := by
  have hN_pos : (0 : ℝ) < (m₁ : ℝ) + (m₂ : ℝ) := by positivity
  set β : ℝ := ((m₁ : ℝ) - (m₂ : ℝ)) / ((m₁ : ℝ) + (m₂ : ℝ))
  have hβ_sq : β ^ 2 ≤ 1 := by
    have hm12 : |((m₁ : ℝ) - (m₂ : ℝ))| ≤ (m₁ : ℝ) + (m₂ : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [show (0 : ℝ) ≤ m₁ from Nat.cast_nonneg _,
        show (0 : ℝ) ≤ m₂ from Nat.cast_nonneg _]
    have hdiv : |β| ≤ 1 := by
      simpa [β, abs_div, abs_of_pos hN_pos] using (div_le_one hN_pos).mpr hm12
    have hle := abs_le.mp hdiv
    nlinarith
  have hbal :
      ((p : ℝ) * K) ^ 2 -
          4 * (F * ((p : ℝ) * K * (((m₁ : ℝ) - (m₂ : ℝ)) / ((m₁ + m₂ : ℕ) : ℝ)) - F)) =
        ((p : ℝ) * K - 2 * F * β) ^ 2 + 4 * F ^ 2 * (1 - β ^ 2) := by
    simp only [β, Nat.cast_add]; ring
  rw [hbal]
  nlinarith [sq_nonneg ((p : ℝ) * K - 2 * F * β), sq_nonneg F]

/-- Exact eigenvalue root multiset of `unequalSplitPinnedPhaseBlock p m₁ m₂ K F`
for `m₁, m₂ > 0`. -/
theorem roots_charpoly_unequalSplitPinnedPhaseBlock (p : ℕ) {m₁ m₂ : ℕ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (K F : ℝ) :
    let q : ℝ := F * ((p : ℝ) * K * (((m₁ : ℝ) - (m₂ : ℝ)) / ((m₁ + m₂ : ℕ) : ℝ)) - F)
    let Δ : ℝ := ((p : ℝ) * K) ^ 2 - 4 * q
    (unequalSplitPinnedPhaseBlock p m₁ m₂ K F).charpoly.roots =
      Multiset.replicate (m₁ - 1) (-(F + (p : ℝ) * K)) +
        Multiset.replicate (m₂ - 1) (F - (p : ℝ) * K) +
        {(-((p : ℝ) * K) + Real.sqrt Δ) / 2, (-((p : ℝ) * K) - Real.sqrt Δ) / 2} := by
  intro q Δ
  have hN_ne : ((m₁ + m₂ : ℕ) : ℝ) ≠ 0 := by positivity
  have hΔ : 0 ≤ Δ := unequalSplit_discrim_nonneg p m₁ m₂ hm₁ hm₂ K F
  have halpha : 2 * ((m₁ : ℝ) / ((m₁ + m₂ : ℕ) : ℝ)) - 1 =
      ((m₁ : ℝ) - (m₂ : ℝ)) / ((m₁ + m₂ : ℕ) : ℝ) := by
    field_simp [hN_ne]; rw [Nat.cast_add]; ring
  have hQ_ne : Polynomial.X ^ 2 + Polynomial.C ((p : ℝ) * K) * Polynomial.X + Polynomial.C q ≠ 0 :=
    monic_quadratic_ne_zero ((p : ℝ) * K) q
  have hW1_ne : (Polynomial.X + Polynomial.C (F + (p : ℝ) * K)) ^ (m₁ - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_add_C_ne_zero _)
  have hW2_ne : (Polynomial.X - Polynomial.C (F - (p : ℝ) * K)) ^ (m₂ - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [charpoly_unequalSplitPinnedPhaseBlock p hm₁ hm₂ K F,
    charpoly_unequalSplitPinnedQuotient, halpha]
  change ((Polynomial.X ^ 2 + Polynomial.C ((p : ℝ) * K) * Polynomial.X + Polynomial.C q) *
      (Polynomial.X + Polynomial.C (F + (p : ℝ) * K)) ^ (m₁ - 1) *
      (Polynomial.X - Polynomial.C (F - (p : ℝ) * K)) ^ (m₂ - 1)).roots = _
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hQ_ne hW1_ne) hW2_ne),
    Polynomial.roots_mul (mul_ne_zero hQ_ne hW1_ne), roots_quadratic_of_discrim_nonneg hΔ,
    Polynomial.roots_pow, Polynomial.roots_X_add_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C]
  simp only [Multiset.nsmul_singleton]
  have hΔ' : ((p : ℝ) * K) ^ 2 - 4 * q = Δ := rfl
  rw [hΔ']
  ac_rfl

/-- Exact stability condition for the two-cluster split-pinned state of cluster sizes `(m₁, m₂)`:
for `1 ≤ p`, `1 ≤ m₁`, `1 ≤ m₂`, `0 < F`, and `0 < K`, all phase eigenvalues are strictly
negative iff `F < (p : ℝ) * K * (((m₁ : ℝ) - (m₂ : ℝ)) / ((m₁ : ℝ) + (m₂ : ℝ)))`, requiring
`m₂ < m₁` and implying the Table 2 envelope `F < (p : ℝ) * K`. -/
theorem unequalSplitPinned_stability_iff {p m₁ m₂ : ℕ} (hp : 1 ≤ p) (hm₁ : 1 ≤ m₁)
    (hm₂ : 1 ≤ m₂) {K F : ℝ} (hF : 0 < F) (hK : 0 < K) :
    (∀ μ ∈ (unequalSplitPinnedPhaseBlock p m₁ m₂ K F).charpoly.roots, μ < 0) ↔
      F < (p : ℝ) * K * (((m₁ : ℝ) - (m₂ : ℝ)) / ((m₁ : ℝ) + (m₂ : ℝ))) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hpK : 0 < (p : ℝ) * K := mul_pos hp_pos hK
  have hN_pos : (0 : ℝ) < (m₁ : ℝ) + (m₂ : ℝ) := by positivity
  set α : ℝ := ((m₁ : ℝ) - (m₂ : ℝ)) / ((m₁ : ℝ) + (m₂ : ℝ))
  set q : ℝ := F * ((p : ℝ) * K * α - F)
  set Δ : ℝ := ((p : ℝ) * K) ^ 2 - 4 * q
  have hΔ_nonneg : 0 ≤ Δ := by
    simpa [Δ, q, α, Nat.cast_add] using unequalSplit_discrim_nonneg p m₁ m₂ hm₁ hm₂ K F
  have hroots := roots_charpoly_unequalSplitPinnedPhaseBlock p hm₁ hm₂ K F
  dsimp only at hroots
  rw [Nat.cast_add m₁ m₂] at hroots
  rw [hroots]
  constructor
  · intro hneg
    have hmem : (-((p : ℝ) * K) + Real.sqrt Δ) / 2 ∈
        Multiset.replicate (m₁ - 1) (-(F + (p : ℝ) * K)) +
          Multiset.replicate (m₂ - 1) (F - (p : ℝ) * K) +
          {(-((p : ℝ) * K) + Real.sqrt Δ) / 2, (-((p : ℝ) * K) - Real.sqrt Δ) / 2} := by
      simp
    have htop := hneg _ hmem
    have hsqrt_lt : Real.sqrt Δ < (p : ℝ) * K := by linarith
    have hsq_lt : Δ < ((p : ℝ) * K) ^ 2 := by
      nlinarith [Real.sq_sqrt hΔ_nonneg, Real.sqrt_nonneg Δ]
    have hq_pos : 0 < q := by simp only [Δ] at hsq_lt; linarith
    have hdiff_pos : 0 < (p : ℝ) * K * α - F := (mul_pos_iff_of_pos_left hF).mp hq_pos
    linarith
  · intro hlt μ hμ
    have hα_le : α ≤ 1 := by
      rw [div_le_one hN_pos]; linarith [show (0 : ℝ) ≤ m₂ from Nat.cast_nonneg _]
    have hFpK : F < (p : ℝ) * K := by nlinarith
    have hq_pos : 0 < q := mul_pos hF (by linarith)
    have hΔ_lt : Δ < ((p : ℝ) * K) ^ 2 := by simp only [Δ]; linarith
    have hsqrt_lt : Real.sqrt Δ < (p : ℝ) * K := by
      rw [← Real.sqrt_sq hpK.le]; exact Real.sqrt_lt_sqrt hΔ_nonneg hΔ_lt
    simp only [Multiset.mem_add, Multiset.mem_replicate] at hμ
    rcases hμ with (⟨_, rfl⟩ | ⟨_, rfl⟩) | hpair
    · linarith
    · linarith
    · rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hpair
      rcases hpair with rfl | rfl
      · linarith
      · linarith [Real.sqrt_nonneg Δ]

theorem unequalSplitPinned_implies_table2_bound {p m₁ m₂ : ℕ} (hp : 1 ≤ p) (hm₁ : 1 ≤ m₁)
    (hm₂ : 1 ≤ m₂) {K F : ℝ} (hF : 0 < F) (hK : 0 < K)
    (hstab : ∀ μ ∈ (unequalSplitPinnedPhaseBlock p m₁ m₂ K F).charpoly.roots, μ < 0) :
    m₂ < m₁ ∧ F < (p : ℝ) * K := by
  have hlt := (unequalSplitPinned_stability_iff hp hm₁ hm₂ hF hK).mp hstab
  have hN_pos : (0 : ℝ) < (m₁ : ℝ) + (m₂ : ℝ) := by positivity
  have hpK : 0 < (p : ℝ) * K := mul_pos (Nat.cast_pos.mpr (by omega)) hK
  have hα_pos : 0 < ((m₁ : ℝ) - (m₂ : ℝ)) / ((m₁ : ℝ) + (m₂ : ℝ)) := by nlinarith
  have hm_lt : m₂ < m₁ :=
    (Nat.cast_lt (α := ℝ)).mp (by linarith [(div_pos_iff_of_pos_right hN_pos).mp hα_pos])
  have hα_le : ((m₁ : ℝ) - (m₂ : ℝ)) / ((m₁ : ℝ) + (m₂ : ℝ)) ≤ 1 := by
    rw [div_le_one hN_pos]; linarith [show (0 : ℝ) ≤ m₂ from Nat.cast_nonneg _]
  exact ⟨hm_lt, by nlinarith⟩

theorem unequalSplitPinned_stability_iff_1D {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {K F : ℝ} (hF : 0 < F) (hK : 0 < K) :
    (∀ μ ∈ (unequalSplitPinnedPhaseBlock 1 m₁ m₂ K F).charpoly.roots, μ < 0) ↔
      F < K * (((m₁ : ℝ) - (m₂ : ℝ)) / ((m₁ : ℝ) + (m₂ : ℝ))) := by
  simpa using unequalSplitPinned_stability_iff (p := 1) (le_refl 1) hm₁ hm₂ hF hK

theorem unequalSplitPinned_stability_iff_2D {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {K F : ℝ} (hF : 0 < F) (hK : 0 < K) :
    (∀ μ ∈ (unequalSplitPinnedPhaseBlock 2 m₁ m₂ K F).charpoly.roots, μ < 0) ↔
      F < 2 * K * (((m₁ : ℝ) - (m₂ : ℝ)) / ((m₁ : ℝ) + (m₂ : ℝ))) := by
  simpa using unequalSplitPinned_stability_iff (p := 2) (by decide) hm₁ hm₂ hF hK

theorem unequalSplitPinned_stability_iff_3D {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {K F : ℝ} (hF : 0 < F) (hK : 0 < K) :
    (∀ μ ∈ (unequalSplitPinnedPhaseBlock 3 m₁ m₂ K F).charpoly.roots, μ < 0) ↔
      F < 3 * K * (((m₁ : ℝ) - (m₂ : ℝ)) / ((m₁ : ℝ) + (m₂ : ℝ))) := by
  simpa using unequalSplitPinned_stability_iff (p := 3) (by decide) hm₁ hm₂ hF hK

end Papers.arxiv_2411_17336

end
