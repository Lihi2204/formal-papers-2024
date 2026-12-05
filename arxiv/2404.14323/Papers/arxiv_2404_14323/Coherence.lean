module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiping Liu, Chengkai Zhu, Hua-Lei Yin, Xin
   Wang, "Quantum Coherence and Distinguishability as Complementary Resources: A
   Resource-Theoretic Perspective from Wave-Particle Duality", arXiv:2404.14323 (v1),
   https://arxiv.org/abs/2404.14323, DOI: https://doi.org/10.1103/PhysRevA.111.062215. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.Channel
public import PaperLib.InformationTheory.QuantumChannel.Instrument
public import PaperLib.InformationTheory.QuantumChannel.Tensor

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Quantum Resource Theory of Coherence: Incoherent States, Free Operations, and POVMs

Formalization of the finite-dimensional quantum resource theory of coherence from
`Main.tex` (Section II and Appendix B):

1. **Completely dephasing channel**: `dephasingChannel`, its entrywise evaluation, idempotence,
   self-duality under the Hilbert–Schmidt inner product, and factorization on bipartite systems.
2. **Incoherent states and maximally coherent states**: `IsIncoherentState`, `IsIncoherentOperator`,
   `maxCoherentVec`, and `maxCoherentState` ($|\Psi_d\rangle = \frac{1}{\sqrt{d}}\sum_i |i\rangle$).
3. **Classes of free operations**: Maximally Incoherent Operations (`IsMIO`), Incoherent Operations
   (`IsIO`), Dephasing-Covariant Incoherent Operations (`IsDIO`), and Strictly Incoherent Operations
   (`IsSIO`), together with the inclusion hierarchy
   $\mathrm{SIO} \subsetneq \mathrm{IO} \subsetneq \mathrm{MIO}$
   and $\mathrm{SIO} \subsetneq \mathrm{DIO} \subsetneq \mathrm{MIO}$ and strict qubit separation
   witnesses on `Fin 2`.
4. **Incoherent POVMs**: `IsIncoherentObservable` ($\Delta(E_m) = E_m$).

## Main declarations

- `Papers.arxiv_2404_14323.dephasingChannel`
- `Papers.arxiv_2404_14323.IsIncoherentState`, `Papers.arxiv_2404_14323.IsIncoherentOperator`
- `Papers.arxiv_2404_14323.maxCoherentVec`, `Papers.arxiv_2404_14323.maxCoherentState`
- `Papers.arxiv_2404_14323.IsMIO`, `Papers.arxiv_2404_14323.IsIO`,
  `Papers.arxiv_2404_14323.IsDIO`, `Papers.arxiv_2404_14323.IsSIO`
- `Papers.arxiv_2404_14323.exists_isIO_not_isDIO`,
  `Papers.arxiv_2404_14323.exists_isIO_not_isSIO`,
  `Papers.arxiv_2404_14323.exists_isMIO_not_isDIO`
- `Papers.arxiv_2404_14323.IsIncoherentObservable`

## Source correspondence

- `Main.tex` (`arXiv:2404.14323v1`), Section II (lines 442–443),
  Appendix B (`\label{appendix: QRT_coherence}`, lines 612–628), and Appendix C (Definition 4,
  line 746).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder
open QuantumInformation

namespace Papers.arxiv_2404_14323

/-! ### 1. Completely dephasing channel -/

section Dephasing

/-- The completely dephasing quantum channel
$\Delta(\rho) = \sum_i |i\rangle\langle i| \rho |i\rangle\langle i|$ on `CStarMatrix n n ℂ`. -/
def dephasingChannel (n : Type*) [Fintype n] [DecidableEq n] : QuantumChannel n n :=
  QuantumChannel.ofSchrodingerKraus (fun i : n ↦ CStarMatrix.stdBasis i i) <| by
    have hterm (s : n) :
        (CStarMatrix.stdBasis s s).conjTranspose * CStarMatrix.stdBasis s s =
          CStarMatrix.stdBasis s s := by
      change star (CStarMatrix.stdBasis s s) * CStarMatrix.stdBasis s s = CStarMatrix.stdBasis s s
      simp
    simp_rw [hterm]
    exact CStarMatrix.one_eq_sum_stdBasis.symm

/-- Definitional unfolding of `dephasingChannel`. -/
theorem dephasingChannel_def (n : Type*) [Fintype n] [DecidableEq n] :
    dephasingChannel n =
      QuantumChannel.ofSchrodingerKraus (fun i : n ↦ CStarMatrix.stdBasis i i) (by
        have hterm (s : n) :
            (CStarMatrix.stdBasis s s).conjTranspose * CStarMatrix.stdBasis s s =
              CStarMatrix.stdBasis s s := by
          change star (CStarMatrix.stdBasis s s) * CStarMatrix.stdBasis s s =
            CStarMatrix.stdBasis s s
          simp
        simp_rw [hterm]
        exact CStarMatrix.one_eq_sum_stdBasis.symm) := rfl

/-- Entrywise evaluation of `dephasingChannel n X`: keeps the diagonal and zeros off-diagonal
entries. -/
@[simp, grind =] theorem dephasingChannel_apply {n : Type*} [Fintype n] [DecidableEq n]
    (X : CStarMatrix n n ℂ) (i j : n) :
    dephasingChannel n X i j = if i = j then X i i else 0 := by
  change (∑ s : n, CStarMatrix.stdBasis s s * X * (CStarMatrix.stdBasis s s).conjTranspose) i j = _
  rw [CStarMatrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply]
    · intro k _ hki
      simp [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki
      simp [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, hij]
    · simp [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, hki]

/-- `dephasingChannel n` maps `stdBasis i j` to `stdBasis i i` when `i = j` and `0` otherwise. -/
@[simp] theorem dephasingChannel_stdBasis {n : Type*} [Fintype n] [DecidableEq n] (i j : n) :
    dephasingChannel n (CStarMatrix.stdBasis i j) =
      if i = j then CStarMatrix.stdBasis i i else 0 := by
  ext a b
  rw [dephasingChannel_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, CStarMatrix.stdBasis_apply]
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha hb; simp
    · simp [ha, Ne.symm hb]
    · simp [Ne.symm ha]
    · simp [Ne.symm ha]
  · simp only [hij, ↓reduceIte, CStarMatrix.stdBasis_apply, CStarMatrix.zero_apply]
    split_ifs with hab hia
    · rcases hia with ⟨rfl, hjb⟩
      exact absurd hjb.symm hij
    · rfl
    · rfl

/-- The completely dephasing channel is idempotent: $\Delta \circ \Delta = \Delta$. -/
@[simp] theorem dephasingChannel_comp_self (n : Type*) [Fintype n] [DecidableEq n] :
    (dephasingChannel n).comp (dephasingChannel n) = dephasingChannel n := by
  refine QuantumChannel.ext fun X ↦ ?_
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Pointwise idempotence of `dephasingChannel n`. -/
@[simp] theorem dephasingChannel_dephasingChannel {n : Type*} [Fintype n] [DecidableEq n]
    (X : CStarMatrix n n ℂ) :
    dephasingChannel n (dephasingChannel n X) = dephasingChannel n X :=
  DFunLike.congr_fun (dephasingChannel_comp_self n) X

/-- The completely dephasing channel is self-adjoint under the Hilbert–Schmidt inner product. -/
@[simp] theorem dual_dephasingChannel (n : Type*) [Fintype n] [DecidableEq n] :
    (dephasingChannel n).toCP.dual = (dephasingChannel n).toCP := by
  refine CompletelyPositiveMap.ext fun X ↦ ?_
  ext i j
  simp only [CompletelyPositiveMap.dual_apply, QuantumChannel.toCP_apply, dephasingChannel_stdBasis]
  by_cases hji : j = i
  · subst hji; simp
  · have hij : i ≠ j := Ne.symm hji
    simp [hji, hij]

/-- Trace duality of `dephasingChannel`:
$\mathrm{Tr}(A \cdot \Delta(B)) = \mathrm{Tr}(\Delta(A) \cdot B)$. -/
theorem trace_mul_dephasingChannel {n : Type*} [Fintype n] [DecidableEq n]
    (A B : CStarMatrix n n ℂ) :
    CStarMatrix.trace (A * dephasingChannel n B) =
      CStarMatrix.trace (dephasingChannel n A * B) := by
  calc CStarMatrix.trace (A * dephasingChannel n B)
      = CStarMatrix.trace (A * (dephasingChannel n).toCP.dual B) := by
        rw [dual_dephasingChannel]; rfl
    _ = CStarMatrix.trace ((dephasingChannel n).toCP A * B) :=
        CompletelyPositiveMap.trace_mul_dual _ A B
    _ = CStarMatrix.trace (dephasingChannel n A * B) := rfl

/-- On a bipartite system `m × n`, the joint dephasing channel factors as
$\Delta_m \otimes \Delta_n$. -/
theorem dephasingChannel_prod_eq_kronecker (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    dephasingChannel (m × n) = (dephasingChannel m).kronecker (dephasingChannel n) := by
  refine QuantumChannel.ext fun X ↦ ?_
  have hbasis (i₁ j₁ : m) (i₂ j₂ : n) :
      dephasingChannel (m × n) (CStarMatrix.stdBasis (i₁, i₂) (j₁, j₂)) =
        ((dephasingChannel m).kronecker (dephasingChannel n))
          (CStarMatrix.stdBasis (i₁, i₂) (j₁, j₂)) := by
    change dephasingChannel (m × n) (CStarMatrix.stdBasis (i₁, i₂) (j₁, j₂)) =
      (dephasingChannel m).toCP.kronecker (dephasingChannel n).toCP
        (CStarMatrix.stdBasis (i₁, i₂) (j₁, j₂))
    rw [dephasingChannel_stdBasis, CompletelyPositiveMap.kronecker_stdBasis]
    simp only [QuantumChannel.toCP_apply, dephasingChannel_stdBasis]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂
    · subst h1 h2
      simp only [↓reduceIte, CStarMatrix.stdBasis_def, CStarMatrix.ofMatrix.symm_apply_apply,
        Matrix.single_kronecker_single, mul_one]
    · simp only [h1, h2, Prod.mk.injEq, and_false, ↓reduceIte, CStarMatrix.stdBasis_def,
        CStarMatrix.ofMatrix.symm_apply_apply]
      exact (Matrix.kronecker_zero _).symm
    · simp only [h1, h2, Prod.mk.injEq, false_and, ↓reduceIte, CStarMatrix.stdBasis_def,
        CStarMatrix.ofMatrix.symm_apply_apply]
      exact (Matrix.zero_kronecker _).symm
    · simp only [h1, h2, Prod.mk.injEq, false_and, ↓reduceIte]
      exact (Matrix.zero_kronecker _).symm
  rw [CStarMatrix.matrix_eq_sum_stdBasis X, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, map_smul, hbasis p.1 q.1 p.2 q.2]

end Dephasing

/-! ### 2. Incoherent states, operators, and maximally coherent states -/

section IncoherentStates

/-- An operator $X \in M_n(\mathbb{C})$ is *incoherent* if $X \ge 0$ and $\Delta(X) = X$. -/
def IsIncoherentOperator {n : Type*} [Fintype n] [DecidableEq n]
    (X : CStarMatrix n n ℂ) : Prop :=
  0 ≤ X ∧ dephasingChannel n X = X

/-- Definitional unfolding of `IsIncoherentOperator`. -/
theorem isIncoherentOperator_def {n : Type*} [Fintype n] [DecidableEq n]
    (X : CStarMatrix n n ℂ) :
    IsIncoherentOperator X = (0 ≤ X ∧ dephasingChannel n X = X) := rfl

/-- Characterization of `IsIncoherentOperator`. -/
@[simp, grind =] theorem isIncoherentOperator_iff {n : Type*} [Fintype n] [DecidableEq n]
    (X : CStarMatrix n n ℂ) :
    IsIncoherentOperator X ↔ 0 ≤ X ∧ dephasingChannel n X = X := Iff.rfl

/-- A density matrix $\rho$ is an *incoherent state* ($\rho \in \mathcal{I}$) if
$\Delta(\rho) = \rho$. -/
def IsIncoherentState {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : CStarMatrix n n ℂ) : Prop :=
  CStarMatrix.IsDensityMatrix ρ ∧ dephasingChannel n ρ = ρ

/-- Definitional unfolding of `IsIncoherentState`. -/
theorem isIncoherentState_def {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : CStarMatrix n n ℂ) :
    IsIncoherentState ρ = (CStarMatrix.IsDensityMatrix ρ ∧ dephasingChannel n ρ = ρ) := rfl

/-- Characterization of `IsIncoherentState`. -/
@[simp, grind =] theorem isIncoherentState_iff {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : CStarMatrix n n ℂ) :
    IsIncoherentState ρ ↔ CStarMatrix.IsDensityMatrix ρ ∧ dephasingChannel n ρ = ρ := Iff.rfl

/-- Every incoherent state is a density matrix. -/
theorem IsIncoherentState.isDensityMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : IsIncoherentState ρ) : CStarMatrix.IsDensityMatrix ρ := hρ.1

/-- Every incoherent state is an incoherent operator. -/
theorem IsIncoherentState.isIncoherentOperator {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : IsIncoherentState ρ) : IsIncoherentOperator ρ :=
  ⟨hρ.1.nonneg, hρ.2⟩

/-- Off-diagonal characterization of `IsIncoherentState`. -/
theorem isIncoherentState_iff_offDiag {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : CStarMatrix n n ℂ) :
    IsIncoherentState ρ ↔ CStarMatrix.IsDensityMatrix ρ ∧ ∀ i j, i ≠ j → ρ i j = 0 := by
  rw [isIncoherentState_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i j hij ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (fun M : CStarMatrix n n ℂ ↦ M i j) h
    simp only [dephasingChannel_apply, hij, ↓reduceIte] at h'
    exact h'.symm
  · ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, h i j hij]

/-- Every computational basis state $|i\rangle\langle i|$ is incoherent. -/
theorem isIncoherentState_stdBasis {n : Type*} [Fintype n] [DecidableEq n] (i : n) :
    IsIncoherentState (CStarMatrix.stdBasis i i) :=
  ⟨CStarMatrix.isDensityMatrix_pure_stdBasis i, by simp⟩

/-- The maximally mixed state $I/d$ is incoherent. -/
theorem isIncoherentState_inv_card_smul_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    IsIncoherentState ((Fintype.card n : ℝ)⁻¹ • (1 : CStarMatrix n n ℂ)) := by
  refine ⟨CStarMatrix.isDensityMatrix_inv_card_smul_one, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Applying `dephasingChannel n` to any density matrix produces an incoherent state. -/
theorem isIncoherentState_dephasingChannel {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    IsIncoherentState (dephasingChannel n ρ) :=
  ⟨(CStarMatrix.isDensityMatrix_iff _).mpr
    ⟨_root_.map_nonneg (dephasingChannel n) hρ.nonneg,
      (dephasingChannel n).trace_map ρ |>.trans hρ.trace_eq_one⟩,
   dephasingChannel_dephasingChannel ρ⟩

/-- Every incoherent state expands diagonally as
$\sum_i (\mathrm{Re}\,\rho_{ii}) |i\rangle\langle i|$. -/
theorem IsIncoherentState.eq_sum_stdBasis {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : IsIncoherentState ρ) :
    ρ = ∑ i : n, ((ρ i i).re : ℂ) • CStarMatrix.stdBasis i i := by
  have hpsd := CStarMatrix.nonneg_iff_posSemidef.mp hρ.1.nonneg
  ext a b
  rw [← hρ.2, dephasingChannel_apply, CStarMatrix.sum_apply]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, CStarMatrix.smul_apply, CStarMatrix.stdBasis_apply, and_self,
        smul_eq_mul, mul_one]
      have him : (ρ a a).im = 0 := by
        have hdiag := hpsd.isHermitian.apply a a
        simp only [RCLike.star_def, Complex.conj_eq_iff_im] at hdiag
        exact hdiag
      exact Complex.ext (by simp) (by simp [him])
    · intro i _ hia; simp [hia]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  · simp only [hab, ↓reduceIte]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    by_cases hia : i = a
    · subst hia; simp [hab]
    · simp [hia]

/-- Kronecker product of two incoherent states is incoherent. -/
theorem isIncoherentState_kronecker {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {ρ₁ : CStarMatrix m m ℂ} {ρ₂ : CStarMatrix n n ℂ}
    (h₁ : IsIncoherentState ρ₁) (h₂ : IsIncoherentState ρ₂) :
    IsIncoherentState (CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm ρ₁ ⊗ₖ CStarMatrix.ofMatrix.symm ρ₂)) := by
  have hdens : CStarMatrix.IsDensityMatrix (CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm ρ₁ ⊗ₖ CStarMatrix.ofMatrix.symm ρ₂)) := by
    rw [CStarMatrix.isDensityMatrix_iff, CStarMatrix.nonneg_iff_posSemidef,
      CStarMatrix.ofMatrix.symm_apply_apply, CStarMatrix.trace_ofMatrix, Matrix.trace_kronecker]
    exact ⟨(CStarMatrix.nonneg_iff_posSemidef.mp h₁.1.nonneg).kronecker
      (CStarMatrix.nonneg_iff_posSemidef.mp h₂.1.nonneg),
      by rw [← CStarMatrix.trace_def, ← CStarMatrix.trace_def, h₁.1.trace_eq_one,
        h₂.1.trace_eq_one, mul_one]⟩
  refine ⟨hdens, ?_⟩
  rw [dephasingChannel_prod_eq_kronecker, QuantumChannel.kronecker_ofMatrix_kronecker]
  simp only [CStarMatrix.ofMatrix.apply_symm_apply, h₁.2, h₂.2]

/-- The maximally coherent state vector $|\Psi_d\rangle = \frac{1}{\sqrt{d}} \sum_{i} |i\rangle$. -/
def maxCoherentVec (n : Type*) [Fintype n] : n → ℂ :=
  fun _ ↦ ((Real.sqrt (Fintype.card n) : ℝ) : ℂ)⁻¹

/-- Definitional unfolding of `maxCoherentVec`. -/
theorem maxCoherentVec_def (n : Type*) [Fintype n] :
    maxCoherentVec n = fun _ ↦ ((Real.sqrt (Fintype.card n) : ℝ) : ℂ)⁻¹ := rfl

/-- Evaluation of `maxCoherentVec n` at any basis index `i`. -/
@[simp, grind =] theorem maxCoherentVec_apply (n : Type*) [Fintype n] (i : n) :
    maxCoherentVec n i = ((Real.sqrt (Fintype.card n) : ℝ) : ℂ)⁻¹ := rfl

/-- The maximally coherent state $\Psi_d = |\Psi_d\rangle\langle\Psi_d|$ on `n`. -/
def maxCoherentState (n : Type*) [Fintype n] : CStarMatrix n n ℂ :=
  CStarMatrix.pureState (maxCoherentVec n)

/-- Definitional unfolding of `maxCoherentState`. -/
theorem maxCoherentState_def (n : Type*) [Fintype n] :
    maxCoherentState n = CStarMatrix.pureState (maxCoherentVec n) := rfl

/-- Entrywise evaluation of `maxCoherentState n`. -/
@[simp, grind =] theorem maxCoherentState_apply (n : Type*) [Fintype n] (i j : n) :
    maxCoherentState n i j = ((Fintype.card n : ℝ) : ℂ)⁻¹ := by
  rw [maxCoherentState_def, CStarMatrix.pureState_apply, maxCoherentVec_apply, maxCoherentVec_apply]
  have hstar : star ((Real.sqrt (Fintype.card n) : ℝ) : ℂ)⁻¹ =
      ((Real.sqrt (Fintype.card n) : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hsq : ((Real.sqrt (Fintype.card n) : ℝ) : ℂ) * ((Real.sqrt (Fintype.card n) : ℝ) : ℂ) =
      ((Fintype.card n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [hstar, ← mul_inv, hsq]

/-- For `[Nonempty n]`, `maxCoherentState n` is a density matrix. -/
theorem isDensityMatrix_maxCoherentState (n : Type*) [Fintype n] [Nonempty n] :
    CStarMatrix.IsDensityMatrix (maxCoherentState n) := by
  rw [CStarMatrix.isDensityMatrix_iff]
  refine ⟨CStarMatrix.pureState_nonneg _, ?_⟩
  rw [CStarMatrix.trace_def, Matrix.trace]
  simp only [CStarMatrix.ofMatrix_symm_apply, Matrix.diag_apply, maxCoherentState_apply,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne : ((Fintype.card n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact mul_inv_cancel₀ hne

end IncoherentStates

/-! ### 3. Free operations in the resource theory of coherence (MIO, IO, DIO, SIO) -/

section FreeOperations

/-- A quantum channel $\Phi$ is a *maximally incoherent operation* ($\Phi \in \mathrm{MIO}$) if it
maps every incoherent state to an incoherent state. -/
def IsMIO {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Φ : QuantumChannel n m) : Prop :=
  ∀ ρ, IsIncoherentState ρ → IsIncoherentState (Φ ρ)

/-- Definitional unfolding of `IsMIO`. -/
theorem isMIO_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Φ : QuantumChannel n m) :
    IsMIO Φ = ∀ ρ, IsIncoherentState ρ → IsIncoherentState (Φ ρ) := rfl

/-- A quantum channel is MIO iff it sends every computational basis state to an incoherent state. -/
theorem isMIO_iff_forall_stdBasis {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (Φ : QuantumChannel n m) :
    IsMIO Φ ↔ ∀ i : n, IsIncoherentState (Φ (CStarMatrix.stdBasis i i)) := by
  refine ⟨fun h i ↦ h _ (isIncoherentState_stdBasis i), fun h ρ hρ ↦ ?_⟩
  refine ⟨(CStarMatrix.isDensityMatrix_iff _).mpr
    ⟨_root_.map_nonneg Φ hρ.1.nonneg, (Φ.trace_map ρ).trans hρ.1.trace_eq_one⟩, ?_⟩
  rw [hρ.eq_sum_stdBasis, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, (h i).2]

/-- The identity channel is MIO. -/
theorem isMIO_id (n : Type*) [Fintype n] [DecidableEq n] :
    IsMIO (QuantumChannel.id n) := fun _ hρ ↦ hρ

/-- Composition of MIO channels is MIO. -/
theorem IsMIO.comp {n k m : Type*} [Fintype n] [Fintype k] [Fintype m]
    [DecidableEq n] [DecidableEq k] [DecidableEq m]
    {Ψ : QuantumChannel k m} {Φ : QuantumChannel n k} (hΨ : IsMIO Ψ) (hΦ : IsMIO Φ) :
    IsMIO (Ψ.comp Φ) :=
  fun ρ hρ ↦ hΨ (Φ ρ) (hΦ ρ hρ)

/-- `dephasingChannel n` is MIO. -/
theorem isMIO_dephasingChannel (n : Type*) [Fintype n] [DecidableEq n] :
    IsMIO (dephasingChannel n) :=
  fun _ hρ ↦ isIncoherentState_dephasingChannel hρ.1

/-- Partial trace over the right subsystem is MIO. -/
theorem isMIO_partialTraceRight (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    IsMIO (QuantumChannel.partialTraceRight m n) := by
  rw [isMIO_iff_forall_stdBasis]
  rintro ⟨i, j⟩
  have htr : QuantumChannel.partialTraceRight m n (CStarMatrix.stdBasis (i, j) (i, j)) =
      CStarMatrix.stdBasis i i := by
    ext a b
    rw [QuantumChannel.partialTraceRight_apply, CStarMatrix.partialTraceRightCP_apply]
    simp only [CStarMatrix.stdBasis_apply, Prod.mk.injEq]
    by_cases ha : i = a <;> by_cases hb : i = b
    · subst ha hb
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · subst ha; simp [hb]
    · subst hb; simp [ha]
    · by_cases hab : a = b <;> simp [ha, hb, hab]
  rw [htr]
  exact isIncoherentState_stdBasis i

/-- Partial trace over the left subsystem is MIO. -/
theorem isMIO_partialTraceLeft (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    IsMIO (QuantumChannel.partialTraceLeft m n) := by
  rw [isMIO_iff_forall_stdBasis]
  rintro ⟨i, j⟩
  have htr : QuantumChannel.partialTraceLeft m n (CStarMatrix.stdBasis (i, j) (i, j)) =
      CStarMatrix.stdBasis j j := by
    ext a b
    rw [QuantumChannel.partialTraceLeft_apply, CStarMatrix.partialTraceLeftCP_apply]
    simp only [CStarMatrix.stdBasis_apply, Prod.mk.injEq]
    by_cases ha : j = a <;> by_cases hb : j = b
    · subst ha hb
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · subst ha; simp [hb]
    · subst hb; simp [ha]
    · by_cases hab : a = b <;> simp [ha, hb, hab]
  rw [htr]
  exact isIncoherentState_stdBasis j

/-- Kronecker product of two MIO channels is MIO. -/
theorem IsMIO.kronecker {n₁ k₁ n₂ k₂ : Type*} [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    [DecidableEq n₁] [DecidableEq k₁] [DecidableEq n₂] [DecidableEq k₂]
    {Φ₁ : QuantumChannel n₁ k₁} {Φ₂ : QuantumChannel n₂ k₂}
    (h₁ : IsMIO Φ₁) (h₂ : IsMIO Φ₂) :
    IsMIO (Φ₁.kronecker Φ₂) := by
  rw [isMIO_iff_forall_stdBasis]
  rintro ⟨i₁, i₂⟩
  have hbasis : CStarMatrix.stdBasis (i₁, i₂) (i₁, i₂) =
      CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis i₁ i₁) ⊗ₖ
          CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis i₂ i₂)) := by
    rw [CStarMatrix.stdBasis_def, CStarMatrix.stdBasis_def, CStarMatrix.stdBasis_def,
      CStarMatrix.ofMatrix.symm_apply_apply, CStarMatrix.ofMatrix.symm_apply_apply,
      Matrix.single_kronecker_single, mul_one]
  rw [hbasis, QuantumChannel.kronecker_ofMatrix_kronecker]
  exact isIncoherentState_kronecker (h₁ _ (isIncoherentState_stdBasis i₁))
    (h₂ _ (isIncoherentState_stdBasis i₂))

/-- A quantum channel $\Phi$ is an *incoherent operation* ($\Phi \in \mathrm{IO}$) if it admits a
finite Schrödinger Kraus representation $\{K_s\}$ whose operators preserve diagonal states:
$\Delta(K_s |i\rangle\langle i| K_s^\dagger) = K_s |i\rangle\langle i| K_s^\dagger$ for all
$s, i$. -/
def IsIO {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Φ : QuantumChannel n m) : Prop :=
  ∃ (r : ℕ) (K : Fin r → CStarMatrix m n ℂ),
    (∀ X, Φ X = CStarMatrix.schrodingerKrausMap K X) ∧
    (∑ s : Fin r, (K s).conjTranspose * K s = 1) ∧
    (∀ (s : Fin r) (i : n),
      dephasingChannel m (K s * CStarMatrix.stdBasis i i * (K s).conjTranspose) =
        K s * CStarMatrix.stdBasis i i * (K s).conjTranspose)

/-- Definitional unfolding of `IsIO`. -/
theorem isIO_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Φ : QuantumChannel n m) :
    IsIO Φ =
      ∃ (r : ℕ) (K : Fin r → CStarMatrix m n ℂ),
        (∀ X, Φ X = CStarMatrix.schrodingerKrausMap K X) ∧
        (∑ s : Fin r, (K s).conjTranspose * K s = 1) ∧
        (∀ (s : Fin r) (i : n),
          dephasingChannel m (K s * CStarMatrix.stdBasis i i * (K s).conjTranspose) =
            K s * CStarMatrix.stdBasis i i * (K s).conjTranspose) := rfl

/-- Every incoherent operation is maximally incoherent ($\mathrm{IO} \subseteq \mathrm{MIO}$). -/
theorem IsIO.isMIO {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {Φ : QuantumChannel n m} (hΦ : IsIO Φ) : IsMIO Φ := by
  rw [isMIO_iff_forall_stdBasis]
  intro i
  obtain ⟨r, K, hK, _, hinc⟩ := hΦ
  refine ⟨(CStarMatrix.isDensityMatrix_iff _).mpr
    ⟨_root_.map_nonneg Φ (CStarMatrix.stdBasis_diag_nonneg i),
      (Φ.trace_map _).trans (CStarMatrix.isDensityMatrix_pure_stdBasis i).trace_eq_one⟩, ?_⟩
  rw [hK, CStarMatrix.schrodingerKrausMap_apply, map_sum]
  exact Finset.sum_congr rfl fun s _ ↦ hinc s i

/-- A quantum channel $\Phi$ is a *dephasing-covariant incoherent operation*
($\Phi \in \mathrm{DIO}$) if it commutes with the completely dephasing channels:
$\Delta_m \circ \Phi = \Phi \circ \Delta_n$. -/
def IsDIO {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Φ : QuantumChannel n m) : Prop :=
  (dephasingChannel m).comp Φ = Φ.comp (dephasingChannel n)

/-- Definitional unfolding of `IsDIO`. -/
theorem isDIO_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Φ : QuantumChannel n m) :
    IsDIO Φ = ((dephasingChannel m).comp Φ = Φ.comp (dephasingChannel n)) := rfl

/-- Pointwise commutation of a DIO channel with `dephasingChannel`. -/
theorem IsDIO.dephasingChannel_apply {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {Φ : QuantumChannel n m} (hΦ : IsDIO Φ)
    (X : CStarMatrix n n ℂ) :
    dephasingChannel m (Φ X) = Φ (dephasingChannel n X) :=
  DFunLike.congr_fun hΦ X

/-- Every dephasing-covariant incoherent operation is maximally incoherent
($\mathrm{DIO} \subseteq \mathrm{MIO}$). -/
theorem IsDIO.isMIO {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {Φ : QuantumChannel n m} (hΦ : IsDIO Φ) : IsMIO Φ := by
  intro ρ hρ
  refine ⟨(CStarMatrix.isDensityMatrix_iff _).mpr
    ⟨_root_.map_nonneg Φ hρ.1.nonneg, (Φ.trace_map ρ).trans hρ.1.trace_eq_one⟩, ?_⟩
  rw [hΦ.dephasingChannel_apply, hρ.2]

/-- `dephasingChannel n` is DIO. -/
theorem isDIO_dephasingChannel (n : Type*) [Fintype n] [DecidableEq n] :
    IsDIO (dephasingChannel n) := rfl

/-- Partial trace over the right subsystem is DIO. -/
theorem isDIO_partialTraceRight (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    IsDIO (QuantumChannel.partialTraceRight m n) := by
  refine QuantumChannel.ext fun X ↦ ?_
  rw [QuantumChannel.comp_apply, QuantumChannel.comp_apply, dephasingChannel_prod_eq_kronecker]
  have hcomp :=
    CompletelyPositiveMap.partialTraceRightCP_comp_kronecker_of_isTracePreserving
      (dephasingChannel m).toCP (dephasingChannel n).isTracePreserving
  exact (DFunLike.congr_fun hcomp X).symm

/-- A quantum channel $\Phi$ is a *strictly incoherent operation* ($\Phi \in \mathrm{SIO}$) if it
admits a finite Schrödinger Kraus representation $\{K_s\}$ such that both $\{K_s\}$ and
$\{K_s^\dagger\}$ preserve diagonal states. -/
def IsSIO {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Φ : QuantumChannel n m) : Prop :=
  ∃ (r : ℕ) (K : Fin r → CStarMatrix m n ℂ),
    (∀ X, Φ X = CStarMatrix.schrodingerKrausMap K X) ∧
    (∑ s : Fin r, (K s).conjTranspose * K s = 1) ∧
    (∀ (s : Fin r) (i : n),
      dephasingChannel m (K s * CStarMatrix.stdBasis i i * (K s).conjTranspose) =
        K s * CStarMatrix.stdBasis i i * (K s).conjTranspose) ∧
    (∀ (s : Fin r) (j : m),
      dephasingChannel n ((K s).conjTranspose * CStarMatrix.stdBasis j j * K s) =
        (K s).conjTranspose * CStarMatrix.stdBasis j j * K s)

/-- Definitional unfolding of `IsSIO`. -/
theorem isSIO_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Φ : QuantumChannel n m) :
    IsSIO Φ =
      ∃ (r : ℕ) (K : Fin r → CStarMatrix m n ℂ),
        (∀ X, Φ X = CStarMatrix.schrodingerKrausMap K X) ∧
        (∑ s : Fin r, (K s).conjTranspose * K s = 1) ∧
        (∀ (s : Fin r) (i : n),
          dephasingChannel m (K s * CStarMatrix.stdBasis i i * (K s).conjTranspose) =
            K s * CStarMatrix.stdBasis i i * (K s).conjTranspose) ∧
        (∀ (s : Fin r) (j : m),
          dephasingChannel n ((K s).conjTranspose * CStarMatrix.stdBasis j j * K s) =
            (K s).conjTranspose * CStarMatrix.stdBasis j j * K s) := rfl

/-- Every strictly incoherent operation is an incoherent operation
($\mathrm{SIO} \subseteq \mathrm{IO}$). -/
theorem IsSIO.isIO {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {Φ : QuantumChannel n m} (hΦ : IsSIO Φ) : IsIO Φ := by
  obtain ⟨r, K, hK, hsum, hinc, _⟩ := hΦ
  exact ⟨r, K, hK, hsum, hinc⟩

/-- Every strictly incoherent operation is dephasing-covariant
($\mathrm{SIO} \subseteq \mathrm{DIO}$). -/
theorem IsSIO.isDIO {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {Φ : QuantumChannel n m} (hΦ : IsSIO Φ) : IsDIO Φ := by
  obtain ⟨r, K, hK, _, hinc, hadj⟩ := hΦ
  refine QuantumChannel.ext fun X ↦ ?_
  rw [QuantumChannel.comp_apply, QuantumChannel.comp_apply]
  have h1 : dephasingChannel m (Φ X) =
      ∑ s : Fin r, dephasingChannel m (K s * X * (K s).conjTranspose) := by
    rw [hK X, CStarMatrix.schrodingerKrausMap_apply, map_sum]
  have h2 : Φ (dephasingChannel n X) =
      ∑ s : Fin r, dephasingChannel m (K s * dephasingChannel n X * (K s).conjTranspose) := by
    rw [hK (dephasingChannel n X), CStarMatrix.schrodingerKrausMap_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hprod : K s * dephasingChannel n X * (K s).conjTranspose =
        ∑ i : n, X i i • (K s * CStarMatrix.stdBasis i i * (K s).conjTranspose) := by
      ext a b
      rw [CStarMatrix.sum_apply]
      simp_rw [CStarMatrix.smul_apply, CStarMatrix.mul_apply]
      simp only [dephasingChannel_apply, CStarMatrix.stdBasis_apply, smul_eq_mul,
        mul_ite, mul_zero]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, mul_one, Finset.mul_sum]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp only [and_self, ↓reduceIte]
            ring
          · intro l _ hli
            simp [Ne.symm hli]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        · intro k _ hki
          simp [Ne.symm hki]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hprod, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hinc s i]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ext j j'
  rw [dephasingChannel_apply, dephasingChannel_apply]
  by_cases hjj : j = j'
  · subst hjj
    simp only [↓reduceIte]
    have hdiag : ((K s).conjTranspose * CStarMatrix.stdBasis j j * K s) =
        dephasingChannel n ((K s).conjTranspose * CStarMatrix.stdBasis j j * K s) :=
      (hadj s j).symm
    have htr (Y : CStarMatrix n n ℂ) :
        (K s * Y * (K s).conjTranspose) j j =
          CStarMatrix.trace ((K s).conjTranspose * CStarMatrix.stdBasis j j * K s * Y) := by
      calc (K s * Y * (K s).conjTranspose) j j
          = CStarMatrix.trace (CStarMatrix.stdBasis j j * (K s * Y * (K s).conjTranspose)) :=
            (CStarMatrix.trace_stdBasis_mul j j _).symm
        _ = CStarMatrix.trace ((CStarMatrix.stdBasis j j * K s) * Y * (K s).conjTranspose) := by
            congr 1
            refine CStarMatrix.ofMatrix.symm.injective ?_
            change CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j) *
                (CStarMatrix.ofMatrix.symm (K s) * CStarMatrix.ofMatrix.symm Y *
                  CStarMatrix.ofMatrix.symm (K s).conjTranspose) =
              CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j) *
                CStarMatrix.ofMatrix.symm (K s) * CStarMatrix.ofMatrix.symm Y *
                CStarMatrix.ofMatrix.symm (K s).conjTranspose
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
        _ = CStarMatrix.trace ((K s).conjTranspose * (CStarMatrix.stdBasis j j * K s) * Y) :=
            CStarMatrix.trace_mul_cycle _ _ _
        _ = CStarMatrix.trace ((K s).conjTranspose * CStarMatrix.stdBasis j j * K s * Y) := by
            congr 1
            refine CStarMatrix.ofMatrix.symm.injective ?_
            change CStarMatrix.ofMatrix.symm (K s).conjTranspose *
                (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j) *
                  CStarMatrix.ofMatrix.symm (K s)) * CStarMatrix.ofMatrix.symm Y =
              CStarMatrix.ofMatrix.symm (K s).conjTranspose *
                CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j) *
                CStarMatrix.ofMatrix.symm (K s) * CStarMatrix.ofMatrix.symm Y
            rw [← Matrix.mul_assoc]
    rw [htr X, htr (dephasingChannel n X), trace_mul_dephasingChannel, ← hdiag]
  · simp [hjj]

/-- Every strictly incoherent operation is maximally incoherent
($\mathrm{SIO} \subseteq \mathrm{MIO}$). -/
theorem IsSIO.isMIO {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {Φ : QuantumChannel n m} (hΦ : IsSIO Φ) : IsMIO Φ :=
  hΦ.isIO.isMIO

/-! #### Strict hierarchy witnesses on `Fin 2` -/

/-- Strict separation $\mathrm{IO} \not\subseteq \mathrm{DIO}$: the qubit channel with rational
Kraus operators $\frac{1}{2}(|0\rangle\langle 0| + |0\rangle\langle 1|)$,
$\frac{1}{2}(|1\rangle\langle 0| - |1\rangle\langle 1|)$, and $\frac{1}{2}|a\rangle\langle b|$
lies in $\mathrm{IO} \setminus \mathrm{DIO}$. -/
theorem exists_isIO_not_isDIO :
    ∃ Φ : QuantumChannel (Fin 2) (Fin 2), IsIO Φ ∧ ¬ IsDIO Φ := by
  let K : Fin 6 → CStarMatrix (Fin 2) (Fin 2) ℂ :=
    ![(1 / 2 : ℂ) • (CStarMatrix.stdBasis 0 0 + CStarMatrix.stdBasis 0 1),
      (1 / 2 : ℂ) • (CStarMatrix.stdBasis 1 0 - CStarMatrix.stdBasis 1 1),
      (1 / 2 : ℂ) • CStarMatrix.stdBasis 0 0,
      (1 / 2 : ℂ) • CStarMatrix.stdBasis 1 0,
      (1 / 2 : ℂ) • CStarMatrix.stdBasis 0 1,
      (1 / 2 : ℂ) • CStarMatrix.stdBasis 1 1]
  have hsum : ∑ s : Fin 6, (K s).conjTranspose * K s = 1 := by
    rw [Fin.sum_univ_six]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, Complex.conj_ofNat] <;>
      norm_num
  let Φ : QuantumChannel (Fin 2) (Fin 2) := QuantumChannel.ofSchrodingerKraus K hsum
  refine ⟨Φ, ⟨6, K, fun _ ↦ rfl, hsum, fun s i ↦ ?_⟩, fun hdio ↦ ?_⟩
  · fin_cases s <;> fin_cases i <;>
      ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [K, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, dephasingChannel_apply]
  · let ρ : CStarMatrix (Fin 2) (Fin 2) ℂ := maxCoherentState (Fin 2)
    have h00 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0)
      (hdio.dephasingChannel_apply ρ)
    have hlhs : dephasingChannel (Fin 2) (Φ ρ) 0 0 = (3 / 4 : ℂ) := by
      rw [dephasingChannel_apply]
      simp only [↓reduceIte]
      change (∑ s : Fin 6, K s * ρ * (K s).conjTranspose) 0 0 = 3 / 4
      rw [CStarMatrix.sum_apply, Fin.sum_univ_six]
      simp [K, ρ, maxCoherentState_apply, CStarMatrix.mul_apply,
        CStarMatrix.conjTranspose_apply, Complex.conj_ofNat]
      norm_num
    have hrhs : Φ (dephasingChannel (Fin 2) ρ) 0 0 = (1 / 2 : ℂ) := by
      change (∑ s : Fin 6, K s * dephasingChannel (Fin 2) ρ * (K s).conjTranspose) 0 0 = 1 / 2
      rw [CStarMatrix.sum_apply, Fin.sum_univ_six]
      simp [K, ρ, maxCoherentState_apply, dephasingChannel_apply,
        CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, Complex.conj_ofNat]
      norm_num
    rw [hlhs, hrhs] at h00
    norm_num at h00

/-- Strict separation $\mathrm{SIO} \subsetneq \mathrm{IO}$ on `Fin 2`. -/
theorem exists_isIO_not_isSIO :
    ∃ Φ : QuantumChannel (Fin 2) (Fin 2), IsIO Φ ∧ ¬ IsSIO Φ := by
  obtain ⟨Φ, hio, hndio⟩ := exists_isIO_not_isDIO
  exact ⟨Φ, hio, fun hsio ↦ hndio hsio.isDIO⟩

/-- Strict separation $\mathrm{DIO} \subsetneq \mathrm{MIO}$ on `Fin 2`. -/
theorem exists_isMIO_not_isDIO :
    ∃ Φ : QuantumChannel (Fin 2) (Fin 2), IsMIO Φ ∧ ¬ IsDIO Φ := by
  obtain ⟨Φ, hio, hndio⟩ := exists_isIO_not_isDIO
  exact ⟨Φ, hio.isMIO, hndio⟩

/-- Every incoherent POVM (`IsIncoherentObservable E`) consists of diagonal effects
$\Delta(E_m) = E_m$. -/
def IsIncoherentObservable {n Ω : Type*} [Fintype n] [Fintype Ω] [DecidableEq n]
    (E : QuantumObservable n Ω) : Prop :=
  ∀ x : Ω, dephasingChannel n (E x) = E x

/-- Definitional unfolding of `IsIncoherentObservable`. -/
theorem isIncoherentObservable_def {n Ω : Type*} [Fintype n] [Fintype Ω] [DecidableEq n]
    (E : QuantumObservable n Ω) :
    IsIncoherentObservable E = ∀ x : Ω, dephasingChannel n (E x) = E x := rfl

/-- Characterization of `IsIncoherentObservable`. -/
@[simp, grind =] theorem isIncoherentObservable_iff {n Ω : Type*} [Fintype n] [Fintype Ω]
    [DecidableEq n] (E : QuantumObservable n Ω) :
    IsIncoherentObservable E ↔ ∀ x : Ω, dephasingChannel n (E x) = E x := Iff.rfl

/-- Computational-basis projective measurement `QuantumObservable.stdBasisProj n` is incoherent. -/
theorem isIncoherentObservable_stdBasisProj (n : Type*) [Fintype n] [DecidableEq n] :
    IsIncoherentObservable (QuantumObservable.stdBasisProj n) := by
  intro i
  simp

/-- Any trivial (coin-flip) observable is incoherent. -/
theorem isIncoherentObservable_trivial (n : Type*) {Ω : Type*} [Fintype n] [Fintype Ω]
    [DecidableEq n] (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) :
    IsIncoherentObservable (QuantumObservable.trivial n p hp hsum) := by
  intro x
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [dephasingChannel_apply]
    simp only [↓reduceIte, QuantumObservable.trivial_apply]
  · simp [dephasingChannel_apply, hij]

end FreeOperations

end Papers.arxiv_2404_14323
