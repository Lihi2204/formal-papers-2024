module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, Guy Bouchitté,
   "Kantorovich-Rubinstein duality theory for the Hessian", arXiv:2412.00516 (v3),
   https://arxiv.org/abs/2412.00516. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Analysis.Matrix.PosSemidefProjection
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.SymmetricNuclearDuality
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Spectral Matrix Join/Meet, Sign Projectors, and SDP Characterizations

Spectral positive part, matrix join $M \vee N$ and meet $M \wedge N$, spectral projectors $P_\pm$,
sign matrix $S = P_+ - P_-$, and the unique semidefinite programming (SDP) characterizations of
Remark 4.2 in *Kantorovich-Rubinstein duality theory for the Hessian* (`arXiv:2412.00516v3`) by
Karol Bołbotowski and Guy Bouchitté, proved under standard Lean axioms:

1. **Spectral positive part and matrix join/meet**: `posSemidefPartSymm`, `matrixJoin`
   ($M + (N - M)_+$), `matrixMeet` ($M - (M - N)_+$), commutativity, symmetry, and Loewner order
   bounds.
2. **Spectral projectors and sign matrix**: `spectralProjNonneg`
   ($P_+ = \mathbf{1}_{[0,\infty)}(N-M)$),
   `spectralProjNeg` ($P_- = \mathbf{1}_{(-\infty,0)}(N-M)$), `spectralSignMatrix` ($P_+ - P_-$),
   involution/contraction properties, and the exact identity
   $\mathrm{tr}(M) + \mathrm{tr}(N) + \|N - M\|_* = 2\,\mathrm{tr}(M \vee N)$.
3. **Unique SDP characterizations (Remark 4.2)**: `trace_matrixJoin_le_and_eq_iff` (least
   majorant) and `le_trace_matrixMeet_and_eq_iff` (greatest symmetric minorant).

## Source correspondence (`grillage_arxivV3.tex`)

* Subsection 4.2 `\label{ex:Gaussian}` (lines 1374–1470) and Remark 4.2 `\label{wedge-vee}`
  (lines 1472–1480): `posSemidefPartSymm`, `matrixJoin`, `matrixMeet`, `spectralProjNonneg`,
  `spectralProjNeg`, `spectralSignMatrix`, `trace_add_trace_add_nuclearNorm_eq`,
  `trace_matrixJoin_le_and_eq_iff`, `le_trace_matrixMeet_and_eq_iff`.
-/

public section

open Filter Set
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2412_00516

/-! ### 1. Matrix Spectral Positive Part, Join/Meet, and Spectral Projectors -/

section MatrixJoinMeetAndProjectors

/-- Spectral positive part $(A)_+ = \mathrm{cfc}(\max(\cdot, 0), A)$ of a real symmetric matrix
$A \in \mathcal{S}^{d \times d}$. -/
noncomputable def posSemidefPartSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (_hA : A.IsSymm) :
    Matrix (Fin d) (Fin d) ℝ :=
  cfc (fun t : ℝ ↦ max t 0) A

/-- Definitional unfolding of `posSemidefPartSymm`. -/
lemma posSemidefPartSymm_def {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    posSemidefPartSymm hA = cfc (fun t : ℝ ↦ max t 0) A := by rfl

/-- Equivalence between `posSemidefPartSymm` and `Matrix.IsHermitian.posSemidefPart`. -/
lemma posSemidefPartSymm_eq_isHermitian_posSemidefPart {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    posSemidefPartSymm hA = (Matrix.isHermitian_iff_isSymm.mpr hA).posSemidefPart :=
  ((Matrix.isHermitian_iff_isSymm.mpr hA).posSemidefPart_eq_cfc).symm

/-- `posSemidefPartSymm hA` is positive semidefinite. -/
theorem posSemidef_posSemidefPartSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    (posSemidefPartSymm hA).PosSemidef := by
  rw [posSemidefPartSymm_eq_isHermitian_posSemidefPart hA]
  exact (Matrix.isHermitian_iff_isSymm.mpr hA).posSemidef_posSemidefPart

/-- `posSemidefPartSymm hA` is symmetric. -/
theorem isSymm_posSemidefPartSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    (posSemidefPartSymm hA).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posSemidef_posSemidefPartSymm hA).isHermitian

/-- Jordan decomposition of a real symmetric matrix: $A_+ - (-A)_+ = A$. -/
theorem posSemidefPartSymm_sub_neg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    posSemidefPartSymm hA - posSemidefPartSymm hA.neg = A := by
  rw [posSemidefPartSymm_eq_isHermitian_posSemidefPart hA,
    posSemidefPartSymm_eq_isHermitian_posSemidefPart hA.neg]
  exact (Matrix.isHermitian_iff_isSymm.mpr hA).posSemidefPart_sub_neg

/-- Matrix join $M \vee N = M + (N - M)_+$ of real symmetric matrices $M, N$. -/
noncomputable def matrixJoin {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.IsSymm) (hN : N.IsSymm) : Matrix (Fin d) (Fin d) ℝ :=
  M + posSemidefPartSymm (hN.sub hM)

/-- Definitional unfolding of `matrixJoin`. -/
lemma matrixJoin_def {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsSymm) (hN : N.IsSymm) :
    matrixJoin M N hM hN = M + posSemidefPartSymm (hN.sub hM) := by rfl

/-- Matrix meet $M \wedge N = M - (M - N)_+$ of real symmetric matrices $M, N$. -/
noncomputable def matrixMeet {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.IsSymm) (hN : N.IsSymm) : Matrix (Fin d) (Fin d) ℝ :=
  M - posSemidefPartSymm (hM.sub hN)

/-- Definitional unfolding of `matrixMeet`. -/
lemma matrixMeet_def {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsSymm) (hN : N.IsSymm) :
    matrixMeet M N hM hN = M - posSemidefPartSymm (hM.sub hN) := by rfl

private lemma posSemidefPartSymm_neg_eq_sub {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.IsSymm) (hN : N.IsSymm) :
    posSemidefPartSymm (hM.sub hN) - posSemidefPartSymm (hN.sub hM) = M - N := by
  have h1 := posSemidefPartSymm_sub_neg (hM.sub hN)
  have hneg : posSemidefPartSymm (hM.sub hN).neg = posSemidefPartSymm (hN.sub hM) := by
    rw [posSemidefPartSymm_def, posSemidefPartSymm_def, neg_sub]
  rwa [hneg] at h1

/-- Symmetric swap formula for the matrix join: $M + (N - M)_+ = N + (M - N)_+$. -/
theorem matrixJoin_eq_add_sub_pos {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.IsSymm) (hN : N.IsSymm) :
    matrixJoin M N hM hN = N + posSemidefPartSymm (hM.sub hN) := by
  have hdiff := congrArg (fun X ↦ N + X + posSemidefPartSymm (hN.sub hM))
    (posSemidefPartSymm_neg_eq_sub M N hM hN).symm
  rw [matrixJoin_def]
  calc M + posSemidefPartSymm (hN.sub hM)
      = N + (M - N) + posSemidefPartSymm (hN.sub hM) := by abel
    _ = N + (posSemidefPartSymm (hM.sub hN) - posSemidefPartSymm (hN.sub hM)) +
          posSemidefPartSymm (hN.sub hM) := hdiff
    _ = N + posSemidefPartSymm (hM.sub hN) := by abel

/-- Commutativity of `matrixJoin`: $M \vee N = N \vee M$. -/
theorem matrixJoin_comm {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.IsSymm) (hN : N.IsSymm) :
    matrixJoin M N hM hN = matrixJoin N M hN hM :=
  matrixJoin_eq_add_sub_pos M N hM hN

/-- Symmetric swap formula for the matrix meet: $M - (M - N)_+ = N - (N - M)_+$. -/
theorem matrixMeet_eq_sub_pos {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.IsSymm) (hN : N.IsSymm) :
    matrixMeet M N hM hN = N - posSemidefPartSymm (hN.sub hM) := by
  have hdiff := congrArg (fun X ↦ N + X - posSemidefPartSymm (hM.sub hN))
    (posSemidefPartSymm_neg_eq_sub M N hM hN).symm
  rw [matrixMeet_def]
  calc M - posSemidefPartSymm (hM.sub hN)
      = N + (M - N) - posSemidefPartSymm (hM.sub hN) := by abel
    _ = N + (posSemidefPartSymm (hM.sub hN) - posSemidefPartSymm (hN.sub hM)) -
          posSemidefPartSymm (hM.sub hN) := hdiff
    _ = N - posSemidefPartSymm (hN.sub hM) := by abel

/-- Commutativity of `matrixMeet`: $M \wedge N = N \wedge M$. -/
theorem matrixMeet_comm {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.IsSymm) (hN : N.IsSymm) :
    matrixMeet M N hM hN = matrixMeet N M hN hM :=
  matrixMeet_eq_sub_pos M N hM hN

/-- `matrixJoin M N` is symmetric. -/
theorem isSymm_matrixJoin {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) : (matrixJoin M N hM hN).IsSymm :=
  hM.add (isSymm_posSemidefPartSymm (hN.sub hM))

/-- `matrixMeet M N` is symmetric. -/
theorem isSymm_matrixMeet {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) : (matrixMeet M N hM hN).IsSymm :=
  hM.sub (isSymm_posSemidefPartSymm (hM.sub hN))

/-- `matrixJoin M N` dominates `M` in the Loewner order. -/
theorem le_matrixJoin_left {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) : M ≤ matrixJoin M N hM hN := by
  rw [Matrix.le_iff, matrixJoin_def, add_sub_cancel_left]
  exact posSemidef_posSemidefPartSymm (hN.sub hM)

/-- `matrixJoin M N` dominates `N` in the Loewner order. -/
theorem le_matrixJoin_right {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) : N ≤ matrixJoin M N hM hN := by
  rw [Matrix.le_iff, matrixJoin_eq_add_sub_pos M N hM hN, add_sub_cancel_left]
  exact posSemidef_posSemidefPartSymm (hM.sub hN)

/-- When `M` is positive semidefinite and `N` is symmetric, `matrixJoin M N` is positive
semidefinite. -/
theorem posSemidef_matrixJoin {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hN : N.IsSymm) :
    (matrixJoin M N (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian) hN).PosSemidef := by
  rw [matrixJoin_def]
  exact hM.add
    (posSemidef_posSemidefPartSymm (hN.sub (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian)))

/-- `matrixMeet M N` is dominated by `M` in the Loewner order. -/
theorem matrixMeet_le_left {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) : matrixMeet M N hM hN ≤ M := by
  rw [Matrix.le_iff, matrixMeet_def, sub_sub_cancel]
  exact posSemidef_posSemidefPartSymm (hM.sub hN)

/-- `matrixMeet M N` is dominated by `N` in the Loewner order. -/
theorem matrixMeet_le_right {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) : matrixMeet M N hM hN ≤ N := by
  rw [Matrix.le_iff, matrixMeet_eq_sub_pos M N hM hN, sub_sub_cancel]
  exact posSemidef_posSemidefPartSymm (hN.sub hM)

/-- Spectral orthogonal projector $P_+ = \mathbf{1}_{[0,\infty)}(N - M)$ onto the nonnegative
eigenspace of $N - M$. -/
noncomputable def spectralProjNonneg {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  cfc ((Set.Ici (0 : ℝ)).indicator 1) (N - M)

/-- Definitional unfolding of `spectralProjNonneg`. -/
lemma spectralProjNonneg_def {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    spectralProjNonneg M N = cfc ((Set.Ici (0 : ℝ)).indicator 1) (N - M) := by rfl

/-- Spectral orthogonal projector $P_- = \mathbf{1}_{(-\infty,0)}(N - M)$ onto the negative
eigenspace of $N - M$. -/
noncomputable def spectralProjNeg {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  cfc ((Set.Iio (0 : ℝ)).indicator 1) (N - M)

/-- Definitional unfolding of `spectralProjNeg`. -/
lemma spectralProjNeg_def {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    spectralProjNeg M N = cfc ((Set.Iio (0 : ℝ)).indicator 1) (N - M) := by rfl

/-- Spectral sign matrix $S = P_+ - P_- \in \mathcal{S}^{d \times d}$ for $N - M$, where
eigenvalue $0$ receives sign $+1$. -/
noncomputable def spectralSignMatrix {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  spectralProjNonneg M N - spectralProjNeg M N

/-- Definitional unfolding of `spectralSignMatrix`. -/
lemma spectralSignMatrix_def {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    spectralSignMatrix M N = spectralProjNonneg M N - spectralProjNeg M N := by rfl

/-- `spectralProjNonneg M N` is Hermitian. -/
lemma spectralProjNonneg_isHermitian {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    (spectralProjNonneg M N).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ (N - M))

/-- `spectralProjNeg M N` is Hermitian. -/
lemma spectralProjNeg_isHermitian {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    (spectralProjNeg M N).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ (N - M))

/-- `spectralProjNonneg M N` is symmetric. -/
theorem isSymm_spectralProjNonneg {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    (spectralProjNonneg M N).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (spectralProjNonneg_isHermitian M N)

/-- `spectralProjNeg M N` is symmetric. -/
theorem isSymm_spectralProjNeg {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    (spectralProjNeg M N).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (spectralProjNeg_isHermitian M N)

/-- `spectralProjNonneg M N` is positive semidefinite. -/
theorem posSemidef_spectralProjNonneg {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    (spectralProjNonneg M N).PosSemidef := by
  rw [spectralProjNonneg_def, ← Matrix.nonneg_iff_posSemidef]
  exact cfc_nonneg fun t _ ↦ by by_cases ht : 0 ≤ t <;> simp [Set.indicator, ht]

/-- `spectralProjNeg M N` is positive semidefinite. -/
theorem posSemidef_spectralProjNeg {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    (spectralProjNeg M N).PosSemidef := by
  rw [spectralProjNeg_def, ← Matrix.nonneg_iff_posSemidef]
  exact cfc_nonneg fun t _ ↦ by by_cases ht : t < 0 <;> simp [Set.indicator, ht]

private lemma cfc_indicator_mul_eq {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) (S T : Set ℝ) {f : ℝ → ℝ}
    (hfg : ∀ t : ℝ, S.indicator 1 t * T.indicator 1 t = f t) :
    cfc (S.indicator (1 : ℝ → ℝ)) (N - M) * cfc (T.indicator (1 : ℝ → ℝ)) (N - M) =
      cfc f (N - M) := by
  have hD : (N - M).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hN.sub hM)
  rw [← cfc_mul _ _ (N - M) ((N - M).finite_real_spectrum.continuousOn _)
    ((N - M).finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun t _ ↦ hfg t

/-- Complementarity of the spectral projectors: $P_+ + P_- = \mathrm{Id}$ for symmetric $M, N$. -/
theorem spectralProjNonneg_add_neg {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) :
    spectralProjNonneg M N + spectralProjNeg M N = 1 := by
  have hD : (N - M).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hN.sub hM)
  rw [spectralProjNonneg_def, spectralProjNeg_def,
    ← cfc_add (N - M) _ _ ((N - M).finite_real_spectrum.continuousOn _)
      ((N - M).finite_real_spectrum.continuousOn _), ← cfc_const_one ℝ (N - M)]
  exact cfc_congr fun t _ ↦ by by_cases ht : 0 ≤ t <;> simp [Set.indicator, ht, not_lt.mpr]

/-- Idempotence of $P_+$: $P_+^2 = P_+$. -/
theorem spectralProjNonneg_mul_self {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) :
    spectralProjNonneg M N * spectralProjNonneg M N = spectralProjNonneg M N := by
  simpa only [spectralProjNonneg_def] using
    cfc_indicator_mul_eq hM hN (Set.Ici 0) (Set.Ici 0) fun t ↦ by
      by_cases ht : 0 ≤ t <;> simp [Set.indicator, ht]

/-- Idempotence of $P_-$: $P_-^2 = P_-$. -/
theorem spectralProjNeg_mul_self {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) :
    spectralProjNeg M N * spectralProjNeg M N = spectralProjNeg M N := by
  simpa only [spectralProjNeg_def] using
    cfc_indicator_mul_eq hM hN (Set.Iio 0) (Set.Iio 0) fun t ↦ by
      by_cases ht : t < 0 <;> simp [Set.indicator, ht]

/-- Orthogonality of $P_+$ and $P_-$: $P_+ P_- = 0$. -/
theorem spectralProjNonneg_mul_neg {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) :
    spectralProjNonneg M N * spectralProjNeg M N = 0 := by
  have hD : (N - M).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hN.sub hM)
  rw [spectralProjNonneg_def, spectralProjNeg_def,
    cfc_indicator_mul_eq hM hN (Set.Ici 0) (Set.Iio 0) (f := 0) fun t ↦ by
      by_cases ht : 0 ≤ t <;> simp [Set.indicator, ht, not_lt.mpr],
    cfc_zero ℝ (N - M)]

/-- Orthogonality of $P_-$ and $P_+$: $P_- P_+ = 0$. -/
theorem spectralProjNeg_mul_nonneg {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) :
    spectralProjNeg M N * spectralProjNonneg M N = 0 := by
  have hD : (N - M).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hN.sub hM)
  rw [spectralProjNonneg_def, spectralProjNeg_def,
    cfc_indicator_mul_eq hM hN (Set.Iio 0) (Set.Ici 0) (f := 0) fun t ↦ by
      by_cases ht : 0 ≤ t <;> simp [Set.indicator, ht, not_lt.mpr],
    cfc_zero ℝ (N - M)]

/-- $(N - M) P_+ = (N - M)_+$. -/
theorem sub_mul_spectralProjNonneg {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) :
    (N - M) * spectralProjNonneg M N = posSemidefPartSymm (hN.sub hM) := by
  have hD : (N - M).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hN.sub hM)
  rw [spectralProjNonneg_def, hD.mul_cfc, posSemidefPartSymm_def]
  exact cfc_congr fun t _ ↦ by
    by_cases ht : 0 ≤ t
    · simp [Set.indicator, ht]
    · simp [Set.indicator, ht, max_eq_right (not_le.mp ht).le]

/-- $P_+ (N - M) = (N - M)_+$. -/
theorem spectralProjNonneg_mul_sub {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) :
    spectralProjNonneg M N * (N - M) = posSemidefPartSymm (hN.sub hM) := by
  have hT := congrArg Matrix.transpose (sub_mul_spectralProjNonneg hM hN)
  rwa [Matrix.transpose_mul, (isSymm_spectralProjNonneg M N).eq, (hN.sub hM).eq,
    (isSymm_posSemidefPartSymm (hN.sub hM)).eq] at hT

/-- $(M - N) P_- = (M - N)_+$. -/
theorem sub_mul_spectralProjNeg {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) :
    (M - N) * spectralProjNeg M N = posSemidefPartSymm (hM.sub hN) := by
  have hmul : posSemidefPartSymm (hN.sub hM) + (N - M) * spectralProjNeg M N = N - M := by
    rw [← sub_mul_spectralProjNonneg hM hN, ← Matrix.mul_add, spectralProjNonneg_add_neg hM hN,
      Matrix.mul_one]
  have hneg : (M - N) * spectralProjNeg M N = -((N - M) * spectralProjNeg M N) := by
    rw [show M - N = -(N - M) by abel, Matrix.neg_mul]
  have h1 : -((N - M) * spectralProjNeg M N) = posSemidefPartSymm (hN.sub hM) - (N - M) := by
    have h0 := congrArg Neg.neg (eq_sub_of_add_eq' hmul)
    simpa [neg_sub] using h0
  have hsub := congrArg (fun X ↦ posSemidefPartSymm (hN.sub hM) + X)
    (posSemidefPartSymm_neg_eq_sub M N hM hN).symm
  calc (M - N) * spectralProjNeg M N
      = posSemidefPartSymm (hN.sub hM) - (N - M) := hneg.trans h1
    _ = posSemidefPartSymm (hN.sub hM) + (M - N) := by abel
    _ = posSemidefPartSymm (hN.sub hM) +
          (posSemidefPartSymm (hM.sub hN) - posSemidefPartSymm (hN.sub hM)) := hsub
    _ = posSemidefPartSymm (hM.sub hN) := by abel

/-- $P_- (M - N) = (M - N)_+$. -/
theorem spectralProjNeg_mul_sub {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) :
    spectralProjNeg M N * (M - N) = posSemidefPartSymm (hM.sub hN) := by
  have hT := congrArg Matrix.transpose (sub_mul_spectralProjNeg hM hN)
  rwa [Matrix.transpose_mul, (isSymm_spectralProjNeg M N).eq, (hM.sub hN).eq,
    (isSymm_posSemidefPartSymm (hM.sub hN)).eq] at hT

/-- Projector decomposition of the join: $M \vee N = M P_- + N P_+$. -/
theorem matrixJoin_eq_mul_proj {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) :
    matrixJoin M N hM hN = M * spectralProjNeg M N + N * spectralProjNonneg M N := by
  rw [matrixJoin_def, ← sub_mul_spectralProjNonneg hM hN]
  have hM1 : M = M * (spectralProjNonneg M N + spectralProjNeg M N) := by
    rw [spectralProjNonneg_add_neg hM hN, Matrix.mul_one]
  conv_lhs => lhs; rw [hM1]
  rw [Matrix.mul_add, Matrix.sub_mul]; abel

/-- Projector decomposition of the meet: $M \wedge N = M P_+ + N P_-$. -/
theorem matrixMeet_eq_mul_proj {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) :
    matrixMeet M N hM hN = M * spectralProjNonneg M N + N * spectralProjNeg M N := by
  rw [matrixMeet_def, ← sub_mul_spectralProjNeg hM hN]
  have hM1 : M = M * (spectralProjNonneg M N + spectralProjNeg M N) := by
    rw [spectralProjNonneg_add_neg hM hN, Matrix.mul_one]
  conv_lhs => lhs; rw [hM1]
  rw [Matrix.mul_add, Matrix.sub_mul]; abel

/-- $(M \wedge N) P_+ = M P_+$. -/
theorem matrixMeet_mul_spectralProjNonneg {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) :
    matrixMeet M N hM hN * spectralProjNonneg M N = M * spectralProjNonneg M N := by
  rw [matrixMeet_eq_mul_proj hM hN, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    spectralProjNonneg_mul_self hM hN, spectralProjNeg_mul_nonneg hM hN, Matrix.mul_zero, add_zero]

/-- $(M \wedge N) P_- = N P_-$. -/
theorem matrixMeet_mul_spectralProjNeg {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) :
    matrixMeet M N hM hN * spectralProjNeg M N = N * spectralProjNeg M N := by
  rw [matrixMeet_eq_mul_proj hM hN, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    spectralProjNonneg_mul_neg hM hN, spectralProjNeg_mul_self hM hN, Matrix.mul_zero, zero_add]

/-- Properties of `spectralSignMatrix`: symmetry, involution $S^2 = 1$, Loewner contraction
$S \in [-1, 1]$, modulus identity $S (N - M) = |N - M|$, and trace duality
$(S (N - M)).\mathrm{trace} = \|N - M\|_*$. -/
theorem spectralSignMatrix_props {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) :
    (spectralSignMatrix M N).IsSymm ∧
      spectralSignMatrix M N * spectralSignMatrix M N = 1 ∧
      spectralSignMatrix M N ∈ Set.Icc (-1 : Matrix (Fin d) (Fin d) ℝ) 1 ∧
      spectralSignMatrix M N * (N - M) = CFC.abs (N - M) ∧
      (spectralSignMatrix M N * (N - M)).trace = Matrix.nuclearNorm (N - M) := by
  have hD : (N - M).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hN.sub hM)
  have hsym : (spectralSignMatrix M N).IsSymm :=
    (isSymm_spectralProjNonneg M N).sub (isSymm_spectralProjNeg M N)
  have hsq : spectralSignMatrix M N * spectralSignMatrix M N = 1 := by
    rw [spectralSignMatrix_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      spectralProjNonneg_mul_self hM hN, spectralProjNonneg_mul_neg hM hN,
      spectralProjNeg_mul_nonneg hM hN, spectralProjNeg_mul_self hM hN]
    simpa [sub_zero, zero_sub, sub_neg_eq_add] using spectralProjNonneg_add_neg hM hN
  have hIcc : spectralSignMatrix M N ∈ Set.Icc (-1 : Matrix (Fin d) (Fin d) ℝ) 1 := by
    have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) = spectralProjNonneg M N + spectralProjNeg M N :=
      (spectralProjNonneg_add_neg hM hN).symm
    refine ⟨?_, ?_⟩
    · rw [Matrix.le_iff, sub_neg_eq_add, h1, spectralSignMatrix_def,
        show spectralProjNonneg M N - spectralProjNeg M N +
            (spectralProjNonneg M N + spectralProjNeg M N) =
            (2 : ℝ) • spectralProjNonneg M N by rw [two_smul]; abel]
      exact (posSemidef_spectralProjNonneg M N).smul (by norm_num)
    · rw [Matrix.le_iff, h1, spectralSignMatrix_def,
        show spectralProjNonneg M N + spectralProjNeg M N -
            (spectralProjNonneg M N - spectralProjNeg M N) =
            (2 : ℝ) • spectralProjNeg M N by rw [two_smul]; abel]
      exact (posSemidef_spectralProjNeg M N).smul (by norm_num)
  have habs : spectralSignMatrix M N * (N - M) = CFC.abs (N - M) := by
    rw [spectralSignMatrix_def, spectralProjNonneg_def, spectralProjNeg_def,
      ← cfc_sub _ _ (N - M) ((N - M).finite_real_spectrum.continuousOn _)
        ((N - M).finite_real_spectrum.continuousOn _),
      hD.cfc_mul, hD.abs_eq_cfc_abs]
    exact cfc_congr fun t _ ↦ by
      by_cases ht : 0 ≤ t
      · simp [Set.indicator, ht, not_lt.mpr ht, abs_of_nonneg ht]
      · simp [Set.indicator, ht, lt_of_not_ge ht, abs_of_neg (lt_of_not_ge ht)]
  exact ⟨hsym, hsq, hIcc, habs, by rw [habs, Matrix.nuclearNorm_eq_trace_abs]⟩

/-- Exact trace-nuclear-norm identity for `matrixJoin`:
$\mathrm{tr}(M) + \mathrm{tr}(N) + \|N - M\|_* = 2\,\mathrm{tr}(M \vee N)$. -/
theorem trace_add_trace_add_nuclearNorm_eq {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) :
    M.trace + N.trace + Matrix.nuclearNorm (N - M) = 2 * (matrixJoin M N hM hN).trace := by
  have h1 := spectralProjNonneg_add_neg hM hN
  have hS := spectralSignMatrix_props hM hN
  have hS_mul : spectralSignMatrix M N * (N - M) =
      posSemidefPartSymm (hN.sub hM) + posSemidefPartSymm (hM.sub hN) := by
    rw [spectralSignMatrix_def, Matrix.sub_mul, spectralProjNonneg_mul_sub hM hN,
      show spectralProjNeg M N * (N - M) = -(spectralProjNeg M N * (M - N)) by
        rw [show N - M = -(M - N) by abel, Matrix.mul_neg],
      spectralProjNeg_mul_sub hM hN, sub_neg_eq_add]
  have hjoin_tr : (2 : ℝ) * (matrixJoin M N hM hN).trace =
      (matrixJoin M N hM hN + matrixJoin N M hN hM).trace := by
    rw [← matrixJoin_comm M N hM hN, Matrix.trace_add, two_mul]
  rw [← hS.2.2.2.2, hS_mul, hjoin_tr, matrixJoin_def, matrixJoin_def,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  ring

end MatrixJoinMeetAndProjectors

/-! ### 2. Remark 4.2: Unique SDP Characterizations of Join and Meet -/

section Remark42SDP

private lemma trace_proj_mul_self {d : ℕ} {P A : Matrix (Fin d) (Fin d) ℝ} (hP : P * P = P) :
    (P * A * P).trace = (A * P).trace := by
  rw [Matrix.trace_mul_cycle, hP, Matrix.trace_mul_comm]

private lemma mul_eq_zero_of_trace_conj_eq_zero {d : ℕ} {D P : Matrix (Fin d) (Fin d) ℝ}
    (hD : D.PosSemidef) (hPh : Pᴴ = P) (htrP : (P * D * P).trace = 0) : D * P = 0 := by
  let S := CFC.sqrt D
  have hSS : S * S = D := CFC.sqrt_mul_sqrt_self D hD.nonneg
  have hprod : (S * P)ᴴ * (S * P) = P * D * P := by
    rw [Matrix.conjTranspose_mul,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).isHermitian.eq,
      hPh, Matrix.mul_assoc P S (S * P), ← Matrix.mul_assoc S S P, hSS, ← Matrix.mul_assoc]
  have hSP : S * P = 0 := by rwa [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, hprod]
  rw [← hSS, Matrix.mul_assoc, hSP, Matrix.mul_zero]

private lemma unique_proj_sdp_char {d : ℕ} {Pplus Pminus A B R X : Matrix (Fin d) (Fin d) ℝ}
    (hP1 : Pplus * Pplus = Pplus) (hP2 : Pminus * Pminus = Pminus)
    (hPsum : Pplus + Pminus = 1) (_hP1h : Pplusᴴ = Pplus) (_hP2h : Pminusᴴ = Pminus)
    (hX_tr : X.trace = (Pplus * A * Pplus).trace + (Pminus * B * Pminus).trace)
    (hX_eq : X = A * Pplus + B * Pminus)
    (hD1 : (Pplus * (R - A) * Pplus).trace = 0 → R * Pplus = A * Pplus)
    (hD2 : (Pminus * (R - B) * Pminus).trace = 0 → R * Pminus = B * Pminus)
    (hp1 : 0 ≤ (Pplus * (R - A) * Pplus).trace)
    (hp2 : 0 ≤ (Pminus * (R - B) * Pminus).trace) :
    X.trace ≤ R.trace ∧ (R.trace = X.trace ↔ R = X) := by
  have hR_tr : R.trace = (Pplus * R * Pplus).trace + (Pminus * R * Pminus).trace := by
    rw [trace_proj_mul_self hP1, trace_proj_mul_self hP2, ← Matrix.trace_add, ← Matrix.mul_add,
      hPsum, Matrix.mul_one]
  have hgap : R.trace - X.trace =
      (Pplus * (R - A) * Pplus).trace + (Pminus * (R - B) * Pminus).trace := by
    rw [hR_tr, hX_tr]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]; ring
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  rw [← Matrix.mul_one R, ← hPsum, Matrix.mul_add, hD1 (by linarith), hD2 (by linarith), hX_eq]

/-- **Remark 4.2 (Least majorant SDP)**: for arbitrary positive semidefinite matrices
$M, N \in \mathcal{S}^{d \times d}_+$, $R = M \vee N$ uniquely minimizes $\mathrm{tr}\,R$ over
all $R \in \mathcal{S}^{d \times d}_+$ satisfying $M \le R$ and $N \le R$. -/
theorem trace_matrixJoin_le_and_eq_iff {d : ℕ} {M N R : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hN : N.PosSemidef) (_hR : R.PosSemidef)
    (hMR : M ≤ R) (hNR : N ≤ R) :
    let hMs := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
    let hNs := Matrix.isHermitian_iff_isSymm.mp hN.isHermitian
    (matrixJoin M N hMs hNs).trace ≤ R.trace ∧
      (R.trace = (matrixJoin M N hMs hNs).trace ↔ R = matrixJoin M N hMs hNs) := by
  intro hMs hNs
  let Pplus := spectralProjNonneg M N; let Pminus := spectralProjNeg M N
  have hP1h : Pplusᴴ = Pplus := (spectralProjNonneg_isHermitian M N).eq
  have hP2h : Pminusᴴ = Pminus := (spectralProjNeg_isHermitian M N).eq
  have hRN : (R - N).PosSemidef := Matrix.le_iff.mp hNR
  have hRM : (R - M).PosSemidef := Matrix.le_iff.mp hMR
  exact unique_proj_sdp_char (spectralProjNonneg_mul_self hMs hNs)
    (spectralProjNeg_mul_self hMs hNs) (spectralProjNonneg_add_neg hMs hNs) hP1h hP2h
    (by rw [matrixJoin_eq_mul_proj hMs hNs, Matrix.trace_add,
          trace_proj_mul_self (spectralProjNonneg_mul_self hMs hNs),
          trace_proj_mul_self (spectralProjNeg_mul_self hMs hNs),
          Matrix.trace_mul_comm M, Matrix.trace_mul_comm N, add_comm])
    (by rw [matrixJoin_eq_mul_proj hMs hNs, add_comm])
    (fun h ↦ sub_eq_zero.mp (by
      simpa [Matrix.sub_mul] using mul_eq_zero_of_trace_conj_eq_zero hRN hP1h h))
    (fun h ↦ sub_eq_zero.mp (by
      simpa [Matrix.sub_mul] using mul_eq_zero_of_trace_conj_eq_zero hRM hP2h h))
    (Matrix.PosSemidef.trace_nonneg (by
      simpa only [Matrix.mul_assoc, hP1h] using hRN.mul_mul_conjTranspose_same Pplus))
    (Matrix.PosSemidef.trace_nonneg (by
      simpa only [Matrix.mul_assoc, hP2h] using hRM.mul_mul_conjTranspose_same Pminus))

/-- **Remark 4.2 (Greatest symmetric minorant SDP)**: for arbitrary real symmetric matrices
$M, N \in \mathcal{S}^{d \times d}$, $R = M \wedge N$ uniquely maximizes $\mathrm{tr}\,R$ over
all real symmetric matrices $R \in \mathcal{S}^{d \times d}$ satisfying $R \le M$ and $R \le N$. -/
theorem le_trace_matrixMeet_and_eq_iff {d : ℕ} {M N R : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) (_hR : R.IsSymm) (hRM : R ≤ M) (hRN : R ≤ N) :
    R.trace ≤ (matrixMeet M N hM hN).trace ∧
      (R.trace = (matrixMeet M N hM hN).trace ↔ R = matrixMeet M N hM hN) := by
  let Pplus := spectralProjNonneg M N; let Pminus := spectralProjNeg M N
  have hP1h : Pplusᴴ = Pplus := (spectralProjNonneg_isHermitian M N).eq
  have hP2h : Pminusᴴ = Pminus := (spectralProjNeg_isHermitian M N).eq
  have hMR : (M - R).PosSemidef := Matrix.le_iff.mp hRM
  have hNR : (N - R).PosSemidef := Matrix.le_iff.mp hRN
  have hneg := unique_proj_sdp_char (R := -R) (X := -(matrixMeet M N hM hN))
    (A := -M) (B := -N) (spectralProjNonneg_mul_self hM hN)
    (spectralProjNeg_mul_self hM hN) (spectralProjNonneg_add_neg hM hN) hP1h hP2h
    (by rw [Matrix.trace_neg, matrixMeet_eq_mul_proj hM hN, Matrix.trace_add,
          trace_proj_mul_self (spectralProjNonneg_mul_self hM hN),
          trace_proj_mul_self (spectralProjNeg_mul_self hM hN),
          Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_neg,
          Matrix.trace_mul_comm M, Matrix.trace_mul_comm N]; ring)
    (by rw [matrixMeet_eq_mul_proj hM hN, Matrix.neg_mul, Matrix.neg_mul, neg_add])
    (fun h ↦ by
      have h1 : (Pplus * (M - R) * Pplus).trace = 0 := by
        rwa [show M - R = -R - -M by abel]
      have hz : (M - R) * Pplus = 0 := mul_eq_zero_of_trace_conj_eq_zero hMR hP1h h1
      rw [Matrix.sub_mul, sub_eq_zero] at hz
      rw [Matrix.neg_mul, Matrix.neg_mul, hz])
    (fun h ↦ by
      have h1 : (Pminus * (N - R) * Pminus).trace = 0 := by
        rwa [show N - R = -R - -N by abel]
      have hz : (N - R) * Pminus = 0 := mul_eq_zero_of_trace_conj_eq_zero hNR hP2h h1
      rw [Matrix.sub_mul, sub_eq_zero] at hz
      rw [Matrix.neg_mul, Matrix.neg_mul, hz])
    (Matrix.PosSemidef.trace_nonneg (by
      simpa only [Matrix.mul_assoc, hP1h, sub_neg_eq_add, neg_add_eq_sub] using
        hMR.mul_mul_conjTranspose_same Pplus))
    (Matrix.PosSemidef.trace_nonneg (by
      simpa only [Matrix.mul_assoc, hP2h, sub_neg_eq_add, neg_add_eq_sub] using
        hNR.mul_mul_conjTranspose_same Pminus))
  simp only [Matrix.trace_neg, neg_le_neg_iff, neg_inj] at hneg
  exact hneg

end Remark42SDP

end Papers.arxiv_2412_00516
