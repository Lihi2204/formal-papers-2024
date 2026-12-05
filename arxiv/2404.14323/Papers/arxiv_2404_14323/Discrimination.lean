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

public import Papers.arxiv_2404_14323.Hierarchy
public import Papers.arxiv_2404_14323.Robustness

import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Quantum State Discrimination via Free Operations and Coherence Manipulation

Formalization of quantum state ensembles, minimum-error POVM and quantum-channel discrimination,
quantum-classical discrimination channels, equivalence of unrestricted POVM discrimination with IO
and MIO channel discrimination, and equivalence of incoherent POVM discrimination with SIO and DIO
channel discrimination.

## Main declarations

- `Papers.arxiv_2404_14323.StateEnsemble`, `Papers.arxiv_2404_14323.povmSuccessProb`,
  `Papers.arxiv_2404_14323.incoherentPovmSuccessProb`,
  `Papers.arxiv_2404_14323.freeChannelSuccessProb`,
  `Papers.arxiv_2404_14323.bipartiteFreeChannelSuccessProb`,
  `Papers.arxiv_2404_14323.exists_povm_eq_povmSuccessProb`
- `Papers.arxiv_2404_14323.qcChannelOfObservable`,
  `Papers.arxiv_2404_14323.IsQuantumClassicalChannel`,
  `Papers.arxiv_2404_14323.freeChannelSuccessProb_eq_qcChannel`,
  `Papers.arxiv_2404_14323.exists_qrt_qcChannel_strict_lt_freeChannelSuccessProb`
- `Papers.arxiv_2404_14323.ioChannelSuccessProb_eq_povmSuccessProb`,
  `Papers.arxiv_2404_14323.mioChannelSuccessProb_eq_povmSuccessProb`,
  `Papers.arxiv_2404_14323.exists_bipartite_isIO_eq_povmSuccessProb`,
  `Papers.arxiv_2404_14323.sioChannelSuccessProb_eq_incoherentPovmSuccessProb`,
  `Papers.arxiv_2404_14323.dioChannelSuccessProb_eq_incoherentPovmSuccessProb`

## Source correspondence
- `Main.tex` (`arXiv:2404.14323v1`), Section II (lines 445–465),
  Section III (Proposition 1 `\label{prop:QSD_IO}`, lines 468–482), Appendix A
  (`\label{appendix: qsd_free}`, lines 582–609), and Appendix C (`\label{appendix: coherence_qsd}`,
  Lemma S5 `\label{lem: QSD_QC}`, Proposition 1, Definition 4, and Lemma S6
  `\label{lem: POVM_DIO_Channel}`, lines 677–776). Proposition 2 and Remark 1 are in
  `Papers/arxiv_2404_14323/MeasurementRobustness.lean`.

## Formalization Notes
- In `arXiv:2404.14323v1`, Appendix C, Lemma S5 (`\label{lem: QSD_QC}`, lines 681–709, first
  supplemental lemma of Appendix C), the proof claims $\Delta \circ \mathcal{N} \in \mathcal{O}$
  for an arbitrary state resource theory $(\mathcal{F}, \mathcal{O})$. When the output
  computational basis is not in $\mathcal{F}$, this can fail
  (`exists_qrt_qcChannel_strict_lt_freeChannelSuccessProb`). Adding post-dephasing closure
  (`freeChannelSuccessProb_eq_qcChannel`) repairs the statement and holds for all coherence classes.
-/

@[expose] public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder
open QuantumInformation

namespace Papers.arxiv_2404_14323

/-! ### 1. Quantum state ensembles -/

section StateEnsemble
/-- A finite-outcome quantum state ensemble $\Omega = \{(p_j, \rho_j)\}_{j \in \kappa}$. -/
@[ext] structure StateEnsemble (n κ : Type*) [Fintype n] [Fintype κ] where
  /-- Prior probability $p_j$ of preparing state $j$. -/
  prob : κ → ℝ
  /-- Quantum density matrix $\rho_j$ prepared for index $j$. -/
  state : κ → CStarMatrix n n ℂ
  /-- Prior probabilities are nonnegative. -/
  prob_nonneg : ∀ j, 0 ≤ prob j
  /-- Prior probabilities sum to `1`. -/
  sum_prob_eq_one : ∑ j, prob j = 1
  /-- Every member state is a density matrix. -/
  isDensityMatrix : ∀ j, CStarMatrix.IsDensityMatrix (state j)

variable {n κ : Type*} [Fintype n] [Fintype κ]

/-- The index type of any `StateEnsemble` is nonempty. -/
theorem StateEnsemble.nonempty_index (Ω : StateEnsemble n κ) : Nonempty κ := by
  by_contra h; rw [not_nonempty_iff] at h; have hs := Ω.sum_prob_eq_one; simp at hs

/-- The Hilbert-space basis type of any `StateEnsemble` is nonempty. -/
theorem StateEnsemble.nonempty_sys (Ω : StateEnsemble n κ) : Nonempty n := by
  obtain ⟨j⟩ := Ω.nonempty_index; exact (Ω.isDensityMatrix j).nonempty

/-- The ensemble average state $\hat{\omega} = \sum_j p_j \rho_j$. -/
def StateEnsemble.averageState (Ω : StateEnsemble n κ) : CStarMatrix n n ℂ :=
  ∑ j : κ, Ω.prob j • Ω.state j

/-- Definitional unfolding of `StateEnsemble.averageState`. -/
theorem StateEnsemble.averageState_def (Ω : StateEnsemble n κ) :
    Ω.averageState = ∑ j : κ, Ω.prob j • Ω.state j := rfl

/-- The ensemble average state $\hat{\omega}$ is a density matrix. -/
theorem StateEnsemble.isDensityMatrix_averageState (Ω : StateEnsemble n κ) :
    CStarMatrix.IsDensityMatrix Ω.averageState := by
  rw [CStarMatrix.isDensityMatrix_iff, StateEnsemble.averageState_def]
  refine ⟨Finset.sum_nonneg fun j _ ↦ smul_nonneg (Ω.prob_nonneg j)
    (Ω.isDensityMatrix j).nonneg, ?_⟩
  rw [trace_sum]; simp_rw [trace_real_smul, (Ω.isDensityMatrix _).trace_eq_one, mul_one]
  rw [← Complex.ofReal_sum, Ω.sum_prob_eq_one, Complex.ofReal_one]

/-- Ancilla-assisted state ensemble $\Omega \otimes \tau = \{(p_j, \rho_j \otimes \tau)\}_{j}$. -/
def StateEnsemble.tensorAncilla {m : Type*} [Fintype m] (Ω : StateEnsemble n κ)
    (τ : CStarMatrix m m ℂ) (hτ : CStarMatrix.IsDensityMatrix τ) : StateEnsemble (n × m) κ where
  prob := Ω.prob
  state j := CStarMatrix.ofMatrix
    (CStarMatrix.ofMatrix.symm (Ω.state j) ⊗ₖ CStarMatrix.ofMatrix.symm τ)
  prob_nonneg := Ω.prob_nonneg
  sum_prob_eq_one := Ω.sum_prob_eq_one
  isDensityMatrix j := by
    rw [CStarMatrix.isDensityMatrix_iff, CStarMatrix.nonneg_iff_posSemidef,
      CStarMatrix.ofMatrix.symm_apply_apply, CStarMatrix.trace_ofMatrix, Matrix.trace_kronecker]
    exact ⟨(CStarMatrix.nonneg_iff_posSemidef.mp (Ω.isDensityMatrix j).nonneg).kronecker
      (CStarMatrix.nonneg_iff_posSemidef.mp hτ.nonneg),
      by rw [← CStarMatrix.trace_def, ← CStarMatrix.trace_def,
        (Ω.isDensityMatrix j).trace_eq_one, hτ.trace_eq_one, mul_one]⟩

/-- Pairwise Hilbert–Schmidt orthogonality $\mathrm{Tr}(\rho_i \rho_j) = 0$ ($i \ne j$). -/
def StateEnsemble.IsMutuallyOrthogonal (Ω : StateEnsemble n κ) : Prop :=
  Pairwise fun i j ↦ CStarMatrix.trace (Ω.state i * Ω.state j) = 0

/-- Characterization of `StateEnsemble.IsMutuallyOrthogonal`. -/
@[simp] theorem StateEnsemble.isMutuallyOrthogonal_iff (Ω : StateEnsemble n κ) :
    Ω.IsMutuallyOrthogonal ↔
      Pairwise fun i j ↦ CStarMatrix.trace (Ω.state i * Ω.state j) = 0 := Iff.rfl
end StateEnsemble

/-! ### 2. POVM and quantum-channel discrimination probabilities -/

section DiscriminationProb
/-- Average success probability $\sum_j p_j \mathrm{Re}\,\mathrm{Tr}(\rho_j E_j)$ of POVM `E`. -/
def povmDiscProb {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    (Ω : StateEnsemble n κ) (E : QuantumObservable n κ) : ℝ :=
  ∑ j : κ, Ω.prob j * (CStarMatrix.trace (Ω.state j * E j)).re

/-- Definitional unfolding of `povmDiscProb`. -/
theorem povmDiscProb_def {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    (Ω : StateEnsemble n κ) (E : QuantumObservable n κ) :
    povmDiscProb Ω E = ∑ j : κ, Ω.prob j * (CStarMatrix.trace (Ω.state j * E j)).re := rfl

/-- Optimal unrestricted POVM discrimination probability $P_{\mathrm{suc}}(\Omega)$. -/
def povmSuccessProb {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    (Ω : StateEnsemble n κ) : ℝ := sSup (Set.range (povmDiscProb Ω))

/-- Definitional unfolding of `povmSuccessProb`. -/
theorem povmSuccessProb_def {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    (Ω : StateEnsemble n κ) : povmSuccessProb Ω = sSup (Set.range (povmDiscProb Ω)) := rfl

/-- Optimal discrimination probability $P_{\mathrm{suc}, \mathcal{M}_{\mathcal{I}}}(\Omega)$ over
incoherent POVMs. -/
def incoherentPovmSuccessProb {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    (Ω : StateEnsemble n κ) : ℝ :=
  sSup { p : ℝ | ∃ E : QuantumObservable n κ, IsIncoherentObservable E ∧ p = povmDiscProb Ω E }

/-- Average success probability
$\sum_j p_j \mathrm{Re}\,\mathrm{Tr}(\Phi(\rho_j)|j\rangle\langle j|)$ of a reduced channel. -/
def channelDiscProb {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    (Ω : StateEnsemble n κ) (Φ : QuantumChannel n κ) : ℝ :=
  ∑ j : κ, Ω.prob j * (CStarMatrix.trace (Φ (Ω.state j) * CStarMatrix.stdBasis j j)).re

/-- Optimal discrimination probability over a set `O` of reduced channels $A \to B$. -/
def freeChannelSuccessProb {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    (Ω : StateEnsemble n κ) (O : Set (QuantumChannel n κ)) : ℝ := sSup (channelDiscProb Ω '' O)

/-- Optimal discrimination probability over all quantum channels $A \to B$. -/
def channelSuccessProb {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    (Ω : StateEnsemble n κ) : ℝ := freeChannelSuccessProb Ω Set.univ

/-- Average success probability
$\sum_j p_j \mathrm{Re}\,\mathrm{Tr}(\Phi(\rho_j)(|j\rangle\langle j|_B \otimes I_{A'}))$ of a
bipartite channel $\Phi : A \to B \times A'$. -/
def bipartiteChannelDiscProb {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] [DecidableEq κ] (Ω : StateEnsemble n κ) (Φ : QuantumChannel n (κ × n)) : ℝ :=
  ∑ j : κ, Ω.prob j * (CStarMatrix.trace (Φ (Ω.state j) *
    CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j) ⊗ₖ 1))).re

/-- Definitional unfolding of `bipartiteChannelDiscProb`. -/
theorem bipartiteChannelDiscProb_def {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] [DecidableEq κ] (Ω : StateEnsemble n κ) (Φ : QuantumChannel n (κ × n)) :
    bipartiteChannelDiscProb Ω Φ = ∑ j : κ, Ω.prob j * (CStarMatrix.trace (Φ (Ω.state j) *
      CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j) ⊗ₖ 1))).re := rfl

/-- Optimal discrimination probability over a set `O` of bipartite channels $A \to B \times A'$. -/
def bipartiteFreeChannelSuccessProb {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    [DecidableEq κ] (Ω : StateEnsemble n κ) (O : Set (QuantumChannel n (κ × n))) : ℝ :=
  sSup (bipartiteChannelDiscProb Ω '' O)

/-- Optimal bipartite channel discrimination probability $\widetilde{P}_{\mathrm{suc}}(\Omega)$. -/
def bipartiteChannelSuccessProb {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] [DecidableEq κ] (Ω : StateEnsemble n κ) : ℝ :=
  bipartiteFreeChannelSuccessProb Ω Set.univ

/-- Every POVM discrimination probability lies in `[0, 1]`. -/
theorem povmDiscProb_mem_Icc {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    (Ω : StateEnsemble n κ) (E : QuantumObservable n κ) :
    0 ≤ povmDiscProb Ω E ∧ povmDiscProb Ω E ≤ 1 := by
  have hnn (j q : κ) : 0 ≤ (CStarMatrix.trace (Ω.state j * E q)).re :=
    (Complex.nonneg_iff.mp (E.prob_nonneg (Ω.isDensityMatrix j) q)).1
  refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (Ω.prob_nonneg j) (hnn j j), ?_⟩
  have hle1 (j : κ) : (CStarMatrix.trace (Ω.state j * E j)).re ≤ 1 := by
    have hsum := congrArg Complex.re (E.sum_prob_eq_one (Ω.isDensityMatrix j))
    simp only [QuantumObservable.prob_apply, Complex.re_sum, Complex.one_re] at hsum
    linarith [Finset.single_le_sum (fun q _ ↦ hnn j q) (Finset.mem_univ j)]
  calc povmDiscProb Ω E ≤ ∑ j : κ, Ω.prob j * 1 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle1 j) (Ω.prob_nonneg j)
    _ = 1 := by simp [Ω.sum_prob_eq_one]

/-- `Set.range (povmDiscProb Ω)` is nonempty and bounded above by `1`. -/
theorem bddAbove_range_povmDiscProb {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    (Ω : StateEnsemble n κ) :
    (Set.range (povmDiscProb Ω)).Nonempty ∧ BddAbove (Set.range (povmDiscProb Ω)) :=
  ⟨⟨_, ⟨QuantumObservable.trivial n Ω.prob Ω.prob_nonneg Ω.sum_prob_eq_one, rfl⟩⟩,
   ⟨1, by rintro _ ⟨E, rfl⟩; exact (povmDiscProb_mem_Icc Ω E).2⟩⟩

/-- Measuring subsystem `B` of $\Phi(\rho_j)$ in the computational basis is equivalent to tracing
out `A'` and measuring `B`. -/
@[simp] theorem channelDiscProb_partialTraceRight_comp {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] [DecidableEq κ] (Ω : StateEnsemble n κ) (Φ : QuantumChannel n (κ × n)) :
    channelDiscProb Ω ((QuantumChannel.partialTraceRight κ n).comp Φ) =
      bipartiteChannelDiscProb Ω Φ := by
  dsimp [channelDiscProb, bipartiteChannelDiscProb]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (Ω.prob j * Complex.re ·) ?_
  rw [CStarMatrix.trace_mul_stdBasis, CStarMatrix.partialTraceRightCP_apply,
    CStarMatrix.trace_def, Matrix.trace]
  simp only [CStarMatrix.ofMatrix_symm_apply, Matrix.diag_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [CStarMatrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    · intro q _ hqj; exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hqj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro q _ hqj; refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [CStarMatrix.mul_apply, Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hqj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Equivalence between bipartite and reduced optimal channel discrimination whenever `O_bip` and
`O_red` are intertwined by `partialTraceRight` and `appendBasisChannel`. -/
theorem bipartiteFreeChannelSuccessProb_eq_freeChannelSuccessProb {n κ : Type*}
    [Fintype n] [Fintype κ] [DecidableEq n] [DecidableEq κ] (Ω : StateEnsemble n κ)
    (O_bip : Set (QuantumChannel n (κ × n))) (O_red : Set (QuantumChannel n κ))
    (h_tr : ∀ Φ ∈ O_bip, (QuantumChannel.partialTraceRight κ n).comp Φ ∈ O_red)
    (h_app : ∀ (i₀ : n), ∀ Ψ ∈ O_red, (appendBasisChannel κ n i₀).comp Ψ ∈ O_bip) :
    bipartiteFreeChannelSuccessProb Ω O_bip = freeChannelSuccessProb Ω O_red := by
  obtain ⟨i₀⟩ := Ω.nonempty_sys
  refine congrArg sSup (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨Φ, hΦ, rfl⟩
    exact ⟨(QuantumChannel.partialTraceRight κ n).comp Φ, h_tr Φ hΦ,
      channelDiscProb_partialTraceRight_comp Ω Φ⟩
  · rintro _ ⟨Ψ, hΨ, rfl⟩
    refine ⟨(appendBasisChannel κ n i₀).comp Ψ, h_app i₀ Ψ hΨ, ?_⟩
    have hcomp : (QuantumChannel.partialTraceRight κ n).comp
        ((appendBasisChannel κ n i₀).comp Ψ) = Ψ :=
      QuantumChannel.ext fun X ↦ DFunLike.congr_fun
        (partialTraceRight_comp_appendBasisChannel κ n i₀) (Ψ X)
    rw [← channelDiscProb_partialTraceRight_comp, hcomp]

section BipartiteReduced
variable {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n] [DecidableEq κ]

/-- Bipartite and reduced optimal discrimination probabilities coincide over all channels. -/
theorem bipartiteChannelSuccessProb_eq_channelSuccessProb (Ω : StateEnsemble n κ) :
    bipartiteChannelSuccessProb Ω = channelSuccessProb Ω :=
  bipartiteFreeChannelSuccessProb_eq_freeChannelSuccessProb Ω Set.univ Set.univ
    (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial)

/-- Bipartite and reduced optimal MIO discrimination probabilities coincide. -/
theorem bipartiteMioChannelSuccessProb_eq_mioChannelSuccessProb (Ω : StateEnsemble n κ) :
    bipartiteFreeChannelSuccessProb Ω { Φ | IsMIO Φ } = freeChannelSuccessProb Ω { Ψ | IsMIO Ψ } :=
  bipartiteFreeChannelSuccessProb_eq_freeChannelSuccessProb Ω { Φ | IsMIO Φ } { Ψ | IsMIO Ψ }
    (fun _ hΦ ↦ (isMIO_partialTraceRight κ n).comp hΦ)
    (fun i₀ _ hΨ ↦ (isSIO_appendBasisChannel κ n i₀).isMIO.comp hΨ)

/-- Bipartite and reduced optimal IO discrimination probabilities coincide. -/
theorem bipartiteIoChannelSuccessProb_eq_ioChannelSuccessProb (Ω : StateEnsemble n κ) :
    bipartiteFreeChannelSuccessProb Ω { Φ | IsIO Φ } = freeChannelSuccessProb Ω { Ψ | IsIO Ψ } :=
  bipartiteFreeChannelSuccessProb_eq_freeChannelSuccessProb Ω { Φ | IsIO Φ } { Ψ | IsIO Ψ }
    (fun _ hΦ ↦ (isIO_partialTraceRight κ n).comp hΦ)
    (fun i₀ _ hΨ ↦ (isSIO_appendBasisChannel κ n i₀).isIO.comp hΨ)

/-- Bipartite and reduced optimal DIO discrimination probabilities coincide. -/
theorem bipartiteDioChannelSuccessProb_eq_dioChannelSuccessProb (Ω : StateEnsemble n κ) :
    bipartiteFreeChannelSuccessProb Ω { Φ | IsDIO Φ } = freeChannelSuccessProb Ω { Ψ | IsDIO Ψ } :=
  bipartiteFreeChannelSuccessProb_eq_freeChannelSuccessProb Ω { Φ | IsDIO Φ } { Ψ | IsDIO Ψ }
    (fun _ hΦ ↦ (isDIO_partialTraceRight κ n).comp hΦ)
    (fun i₀ _ hΨ ↦ (isSIO_appendBasisChannel κ n i₀).isDIO.comp hΨ)

/-- Bipartite and reduced optimal SIO discrimination probabilities coincide. -/
theorem bipartiteSioChannelSuccessProb_eq_sioChannelSuccessProb (Ω : StateEnsemble n κ) :
    bipartiteFreeChannelSuccessProb Ω { Φ | IsSIO Φ } = freeChannelSuccessProb Ω { Ψ | IsSIO Ψ } :=
  bipartiteFreeChannelSuccessProb_eq_freeChannelSuccessProb Ω { Φ | IsSIO Φ } { Ψ | IsSIO Ψ }
    (fun _ hΦ ↦ (isSIO_partialTraceRight κ n).comp hΦ)
    (fun i₀ _ hΨ ↦ (isSIO_appendBasisChannel κ n i₀).comp hΨ)

end BipartiteReduced

/-- Compactness attainment: there exists an optimal POVM achieving `povmSuccessProb Ω`. -/
theorem exists_povm_eq_povmSuccessProb {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    (Ω : StateEnsemble n κ) :
    ∃ E : QuantumObservable n κ, povmDiscProb Ω E = povmSuccessProb Ω := by
  let S : Set (κ → n → n → ℂ) :=
    (⋂ (q : κ) (x : n → ℂ),
      { f | 0 ≤ (∑ a, ∑ b, star (x a) * f q a b * x b).re } ∩
        { f | 0 = (∑ a, ∑ b, star (x a) * f q a b * x b).im }) ∩
      ⋂ (a : n) (b : n), { f | ∑ q : κ, f q a b = if a = b then 1 else 0 }
  have hmem (f : κ → n → n → ℂ) :
      f ∈ S ↔ (∀ q, 0 ≤ CStarMatrix.ofMatrix (Matrix.of (f q))) ∧
        ∑ q, CStarMatrix.ofMatrix (Matrix.of (f q)) = 1 := by
    simp only [S, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred,
      CStarMatrix.nonneg_iff_forall_sum_nonneg, Complex.nonneg_iff]
    refine and_congr (forall_congr' fun _ ↦ forall_congr' fun _ ↦ by simp)
      ⟨fun h ↦ ?_, fun h a b ↦ ?_⟩
    · ext a b; simpa [CStarMatrix.sum_apply, CStarMatrix.one_apply] using h a b
    · simpa [CStarMatrix.sum_apply, CStarMatrix.one_apply] using
        congrArg (fun M : CStarMatrix n n ℂ ↦ M a b) h
  have hClosed : IsClosed S := by
    refine IsClosed.inter (isClosed_iInter fun q ↦ isClosed_iInter fun x ↦ ?_)
      (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_eq (by fun_prop) continuous_const)
    have hq : Continuous (fun f : κ → n → n → ℂ ↦ ∑ a, ∑ b, star (x a) * f q a b * x b) := by
      fun_prop
    exact (isClosed_le continuous_const (Complex.continuous_re.comp hq)).inter
      (isClosed_eq continuous_const (Complex.continuous_im.comp hq))
  have hCompactB : IsCompact (Set.pi Set.univ fun _ : κ ↦ Set.pi Set.univ fun _ : n ↦
      Set.pi Set.univ fun _ : n ↦ Metric.closedBall (0 : ℂ) (Fintype.card n : ℝ)) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_closedBall (0 : ℂ) (Fintype.card n : ℝ)
  have hCompactS : IsCompact S := hCompactB.of_isClosed_subset hClosed fun f hf q _ a _ b _ ↦ by
    obtain ⟨hnn, hsum⟩ := (hmem f).mp hf; rw [Metric.mem_closedBall, dist_zero_right]
    have hsum_tr := congrArg (fun M ↦ (CStarMatrix.trace M).re) hsum
    rw [trace_sum, Complex.re_sum, CStarMatrix.trace_one, Complex.natCast_re] at hsum_tr
    exact (norm_entry_le_re_trace_of_nonneg (hnn q) a b).trans <| by
      linarith [Finset.single_le_sum (fun r _ ↦ (trace_re_nonneg_of_nonneg (hnn r)).1)
        (Finset.mem_univ q)]
  let E₀ := QuantumObservable.trivial n Ω.prob Ω.prob_nonneg Ω.sum_prob_eq_one
  have hSne : S.Nonempty := ⟨fun q a b ↦ E₀ q a b, (hmem _).mpr ⟨E₀.nonneg, E₀.sum_eq_one⟩⟩
  let g : (κ → n → n → ℂ) → ℝ := fun f ↦
    ∑ j : κ, Ω.prob j * (∑ a : n, ∑ b : n, Ω.state j a b * f j b a).re
  obtain ⟨f_opt, hf_opt, hmax⟩ := hCompactS.exists_isMaxOn hSne
    (show Continuous g by dsimp [g]; fun_prop).continuousOn
  obtain ⟨hnn_opt, hsum_opt⟩ := (hmem f_opt).mp hf_opt
  let E_opt : QuantumObservable n κ :=
    QuantumObservable.mk (fun q ↦ CStarMatrix.ofMatrix (Matrix.of (f_opt q))) hnn_opt hsum_opt
  have hg_eq (E : QuantumObservable n κ) : g (fun q a b ↦ E q a b) = povmDiscProb Ω E := by
    dsimp [g, povmDiscProb]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (Ω.prob j * Complex.re ·) ?_
    simp [CStarMatrix.trace_def, Matrix.trace, Matrix.mul_apply]
  refine ⟨E_opt, le_antisymm (le_csSup (bddAbove_range_povmDiscProb Ω).2 ⟨E_opt, rfl⟩)
    (csSup_le (bddAbove_range_povmDiscProb Ω).1 ?_)⟩
  rintro _ ⟨E, rfl⟩
  have hle : g (fun q a b ↦ E q a b) ≤ g (fun q a b ↦ E_opt q a b) :=
    hmax ((hmem _).mpr ⟨E.nonneg, E.sum_eq_one⟩)
  rwa [hg_eq E, hg_eq E_opt] at hle
end DiscriminationProb

/-! ### 3. Quantum-classical channels, post-dephasing reduction, and counterexample -/

section QuantumClassical
variable {n κ : Type*} [Fintype n] [Fintype κ]

/-- The quantum-classical channel $X \mapsto \sum_j \mathrm{Tr}(X E_j)\,|j\rangle\langle j|$
associated with a POVM `E`. -/
def qcChannelOfObservable [DecidableEq n] [DecidableEq κ]
    (E : QuantumObservable n κ) : QuantumChannel n κ :=
  ⟨CompletelyPositiveMap.sumCP Finset.univ fun j : κ ↦
      QuantumInstrument.measureAndPrepare E (CStarMatrix.stdBasis j j)
        (CStarMatrix.isDensityMatrix_pure_stdBasis j) j,
   fun X ↦ by
     change CStarMatrix.trace (CompletelyPositiveMap.sumCP Finset.univ _ X) = CStarMatrix.trace X
     rw [CompletelyPositiveMap.sumCP_apply, CStarMatrix.trace_sum]
     simp only [QuantumInstrument.measureAndPrepare_apply, CStarMatrix.trace_smul,
       CStarMatrix.trace_stdBasis, ↓reduceIte, smul_eq_mul, mul_one, ← CStarMatrix.trace_sum,
       ← Finset.mul_sum, E.sum_eq_one]⟩

/-- Pointwise evaluation of `qcChannelOfObservable`. -/
@[simp, grind =] theorem qcChannelOfObservable_apply [DecidableEq n] [DecidableEq κ]
    (E : QuantumObservable n κ) (X : CStarMatrix n n ℂ) :
    qcChannelOfObservable E X = ∑ j : κ, CStarMatrix.trace (X * E j) • CStarMatrix.stdBasis j j :=
  CompletelyPositiveMap.sumCP_apply Finset.univ _ X

/-- A channel $\Phi : A \to B$ is *quantum-classical* if it has form `qcChannelOfObservable E`. -/
def IsQuantumClassicalChannel [DecidableEq n] [DecidableEq κ] (Φ : QuantumChannel n κ) : Prop :=
  ∃ E : QuantumObservable n κ, Φ = qcChannelOfObservable E

/-- Discrimination probability of `qcChannelOfObservable E` equals `povmDiscProb Ω E`. -/
@[simp] theorem channelDiscProb_qcChannelOfObservable [DecidableEq n] [DecidableEq κ]
    (Ω : StateEnsemble n κ) (E : QuantumObservable n κ) :
    channelDiscProb Ω (qcChannelOfObservable E) = povmDiscProb Ω E := by
  dsimp [channelDiscProb, povmDiscProb]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (Ω.prob j * Complex.re ·) ?_
  rw [qcChannelOfObservable_apply, CStarMatrix.trace_mul_stdBasis, CStarMatrix.sum_apply,
    Finset.sum_eq_single j]
  · simp
  · intro q _ hqj; simp [hqj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- A channel $\Phi : A \to B$ is quantum-classical iff $\Delta_\kappa \circ \Phi = \Phi$. -/
theorem isQuantumClassicalChannel_iff_dephasingChannel_comp [DecidableEq n] [DecidableEq κ]
    (Φ : QuantumChannel n κ) : IsQuantumClassicalChannel Φ ↔ (dephasingChannel κ).comp Φ = Φ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨E, rfl⟩; refine QuantumChannel.ext fun X ↦ ?_
    rw [QuantumChannel.comp_apply, qcChannelOfObservable_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  · let E : QuantumObservable n κ :=
      QuantumObservable.mk (fun j ↦ Φ.toCP.dual (CStarMatrix.stdBasis j j))
        (fun j ↦ _root_.map_nonneg Φ.toCP.dual (CStarMatrix.stdBasis_diag_nonneg j))
        (by rw [← map_sum, ← CStarMatrix.one_eq_sum_stdBasis, Φ.dual_one])
    refine ⟨E, QuantumChannel.ext fun X ↦ ?_⟩
    have hX := (DFunLike.congr_fun h X).symm; rw [QuantumChannel.comp_apply] at hX
    rw [hX, qcChannelOfObservable_apply]; ext a b
    rw [dephasingChannel_apply, CStarMatrix.sum_apply]
    by_cases hab : a = b
    · subst hab; rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, CStarMatrix.smul_apply, CStarMatrix.stdBasis_apply, and_self,
          smul_eq_mul, mul_one, E, QuantumObservable.mk_apply, CompletelyPositiveMap.trace_mul_dual,
          QuantumChannel.toCP_apply, CStarMatrix.trace_mul_stdBasis]
      · intro j _ hja; simp [hja]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    · simp only [hab, ↓reduceIte]; refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
      by_cases hja : j = a <;> [(subst hja; simp [hab]); simp [hja]]

/-- Post-composing a channel with `dephasingChannel κ` preserves `channelDiscProb`. -/
@[simp] theorem channelDiscProb_dephasingChannel_comp [DecidableEq κ]
    (Ω : StateEnsemble n κ) (Φ : QuantumChannel n κ) :
    channelDiscProb Ω ((dephasingChannel κ).comp Φ) = channelDiscProb Ω Φ := by
  dsimp [channelDiscProb]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (Ω.prob j * Complex.re ·) ?_
  rw [← trace_mul_dephasingChannel, dephasingChannel_stdBasis]; simp only [↓reduceIte]

/-- Every reduced channel discrimination probability lies in `[0, 1]`. -/
theorem channelDiscProb_le_one [DecidableEq κ]
    (Ω : StateEnsemble n κ) (Φ : QuantumChannel n κ) : channelDiscProb Ω Φ ≤ 1 := by
  classical
  obtain ⟨E, hE⟩ := (isQuantumClassicalChannel_iff_dephasingChannel_comp
    ((dephasingChannel κ).comp Φ)).mpr
      (QuantumChannel.ext fun X ↦ by simp [QuantumChannel.comp_apply])
  rw [← channelDiscProb_dephasingChannel_comp, hE, channelDiscProb_qcChannelOfObservable]
  exact (povmDiscProb_mem_Icc Ω E).2

/-- For any set of free operations `O` closed under post-composition with `dephasingChannel κ`,
the optimal discrimination probability over `O` equals that over quantum-classical channels in
`O`. -/
theorem freeChannelSuccessProb_eq_qcChannel [DecidableEq n] [DecidableEq κ]
    (Ω : StateEnsemble n κ) (O : Set (QuantumChannel n κ))
    (hO : ∀ Φ ∈ O, (dephasingChannel κ).comp Φ ∈ O) :
    freeChannelSuccessProb Ω O =
      freeChannelSuccessProb Ω { Φ ∈ O | IsQuantumClassicalChannel Φ } := by
  refine congrArg sSup (Set.Subset.antisymm ?_ (Set.image_mono fun _ h ↦ h.1))
  rintro _ ⟨Φ, hΦ, rfl⟩
  refine ⟨(dephasingChannel κ).comp Φ, ⟨hO Φ hΦ, ?_⟩, channelDiscProb_dephasingChannel_comp Ω Φ⟩
  rw [isQuantumClassicalChannel_iff_dephasingChannel_comp]
  exact QuantumChannel.ext fun X ↦ by simp [QuantumChannel.comp_apply]

/-- If `Φ ∈ O` achieves `freeChannelSuccessProb Ω O` and `O` is closed under post-dephasing, then
`(dephasingChannel κ).comp Φ ∈ O` is a quantum-classical channel achieving the same value. -/
theorem isQuantumClassicalChannel_dephasingChannel_comp_of_optimal [DecidableEq n] [DecidableEq κ]
    (Ω : StateEnsemble n κ) (O : Set (QuantumChannel n κ))
    (hO : ∀ Φ ∈ O, (dephasingChannel κ).comp Φ ∈ O) {Φ : QuantumChannel n κ}
    (hΦ : Φ ∈ O) (hopt : channelDiscProb Ω Φ = freeChannelSuccessProb Ω O) :
    (dephasingChannel κ).comp Φ ∈ O ∧
      IsQuantumClassicalChannel ((dephasingChannel κ).comp Φ) ∧
      channelDiscProb Ω ((dephasingChannel κ).comp Φ) = freeChannelSuccessProb Ω O :=
  ⟨hO Φ hΦ, (isQuantumClassicalChannel_iff_dephasingChannel_comp _).mpr
     (QuantumChannel.ext fun X ↦ by simp [QuantumChannel.comp_apply]),
   (channelDiscProb_dephasingChannel_comp Ω Φ).trans hopt⟩

/-- Sharp counterexample when post-dephasing closure is omitted: there exists a qubit state
resource theory `(F, O)` and an orthogonal qubit ensemble `Ω` with `QuantumChannel.id (Fin 2) ∈ O`
and `freeChannelSuccessProb Ω O = 1`, whereas `{ Φ ∈ O | IsQuantumClassicalChannel Φ }` is nonempty
and every quantum-classical channel in `O` satisfies `channelDiscProb Ω Φ ≤ 49 / 50 < 1`. -/
theorem exists_qrt_qcChannel_strict_lt_freeChannelSuccessProb :
    ∃ (F : Set (CStarMatrix (Fin 2) (Fin 2) ℂ)) (O : Set (QuantumChannel (Fin 2) (Fin 2)))
      (Ω : StateEnsemble (Fin 2) (Fin 2)),
      (∀ ρ ∈ F, CStarMatrix.IsDensityMatrix ρ) ∧ F.Nonempty ∧
      (∀ Φ ∈ O, ∀ ρ ∈ F, Φ ρ ∈ F) ∧ QuantumChannel.id (Fin 2) ∈ O ∧
      { Φ ∈ O | IsQuantumClassicalChannel Φ }.Nonempty ∧ freeChannelSuccessProb Ω O = 1 ∧
      (∀ Φ ∈ O, IsQuantumClassicalChannel Φ → channelDiscProb Ω Φ ≤ 49 / 50) ∧
      freeChannelSuccessProb Ω { Φ ∈ O | IsQuantumClassicalChannel Φ } <
        freeChannelSuccessProb Ω O := by
  let e₀ : Fin 2 → ℂ := ![(4 / 5 : ℝ), (3 / 5 : ℝ)]
  let e₁ : Fin 2 → ℂ := ![(3 / 5 : ℝ), (-4 / 5 : ℝ)]
  have hunit (a b : ℝ) (hab : a * a + b * b = 1) :
      CStarMatrix.IsDensityMatrix (CStarMatrix.pureState ![(a : ℂ), (b : ℂ)]) :=
    CStarMatrix.isDensityMatrix_pureState <| by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, ← Complex.ofReal_add, hab, Complex.ofReal_one]
  have he₀ : CStarMatrix.IsDensityMatrix (CStarMatrix.pureState e₀) := hunit _ _ (by norm_num)
  have he₁ : CStarMatrix.IsDensityMatrix (CStarMatrix.pureState e₁) := hunit _ _ (by norm_num)
  let F : Set (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    { ρ | CStarMatrix.IsDensityMatrix ρ ∧ ∃ p : ℝ,
        ρ = (p : ℂ) • CStarMatrix.pureState e₀ + ((1 - p : ℝ) : ℂ) • CStarMatrix.pureState e₁ }
  let O : Set (QuantumChannel (Fin 2) (Fin 2)) := { Φ | ∀ ρ ∈ F, Φ ρ ∈ F }
  let Ω : StateEnsemble (Fin 2) (Fin 2) :=
    ⟨fun _ ↦ 1 / 2, fun j ↦ CStarMatrix.stdBasis j j, fun _ ↦ by norm_num,
     by rw [Fin.sum_univ_two]; norm_num, CStarMatrix.isDensityMatrix_pure_stdBasis⟩
  have he₀_mem : CStarMatrix.pureState e₀ ∈ F := ⟨he₀, 1, by simp⟩
  have he₁_mem : CStarMatrix.pureState e₁ ∈ F := ⟨he₁, 0, by simp⟩
  let μ : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)
  have hμ_mem : μ ∈ F := ⟨CStarMatrix.isDensityMatrix_inv_card_smul_one, 1 / 2, by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [μ, e₀, e₁, CStarMatrix.pureState_apply, Complex.real_smul] <;> norm_num⟩
  let Φ₀ : QuantumChannel (Fin 2) (Fin 2) :=
    QuantumChannel.replace μ CStarMatrix.isDensityMatrix_inv_card_smul_one
  have hΦ₀_mem : Φ₀ ∈ { Φ ∈ O | IsQuantumClassicalChannel Φ } :=
    ⟨fun ρ hρ ↦ by simp only [Φ₀, QuantumChannel.replace_apply, hρ.1.trace_eq_one, one_smul]
                   exact hμ_mem,
     (isQuantumClassicalChannel_iff_dephasingChannel_comp Φ₀).mpr <| QuantumChannel.ext fun X ↦ by
       ext i j; by_cases hij : i = j <;> simp [Φ₀, μ, dephasingChannel_apply, hij]⟩
  have hsup_O : freeChannelSuccessProb Ω O = 1 := by
    refine le_antisymm (csSup_le ⟨_, ⟨QuantumChannel.id (Fin 2), fun _ h ↦ h, rfl⟩⟩
      (by rintro _ ⟨Φ, _, rfl⟩; exact channelDiscProb_le_one Ω Φ)) ?_
    have hid_val : channelDiscProb Ω (QuantumChannel.id (Fin 2)) = 1 := by simp [channelDiscProb, Ω]
    rw [← hid_val]; exact le_csSup ⟨1, by rintro _ ⟨Φ, _, rfl⟩; exact channelDiscProb_le_one Ω Φ⟩
      ⟨QuantumChannel.id (Fin 2), fun _ h ↦ h, rfl⟩
  have hqc_bound (Φ : QuantumChannel (Fin 2) (Fin 2)) (hΦ : Φ ∈ O)
      (hqc : IsQuantumClassicalChannel Φ) : channelDiscProb Ω Φ ≤ 49 / 50 := by
    obtain ⟨M, rfl⟩ := hqc
    have hdiag_mem (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) (hρ : ρ ∈ F) :
        (CStarMatrix.trace (ρ * M 0)).re = 1 / 2 := by
      obtain ⟨_, p, hp⟩ := hΦ ρ hρ
      have h01 := congrArg (fun X : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ (X 0 1).re) hp
      have h00 := congrArg (fun X : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ (X 0 0).re) hp
      simp only [qcChannelOfObservable_apply, Fin.sum_univ_two, CStarMatrix.add_apply,
        CStarMatrix.smul_apply, CStarMatrix.stdBasis_apply, CStarMatrix.pureState_apply,
        Fin.isValue, zero_ne_one, and_false, and_self, one_ne_zero, false_and, ↓reduceIte,
        smul_eq_mul, mul_zero, mul_one, add_zero, e₀, e₁, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im] at h01 h00
      norm_num at h01 h00; linarith
    have heq0 := hdiag_mem _ he₀_mem; have heq1 := hdiag_mem _ he₁_mem
    simp only [CStarMatrix.trace_def, Matrix.trace, Fin.sum_univ_two,
      CStarMatrix.ofMatrix_symm_apply, Matrix.diag_apply, CStarMatrix.mul_apply,
      CStarMatrix.pureState_apply, e₀, e₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] at heq0 heq1
    norm_num at heq0 heq1
    have hquad := (Complex.nonneg_iff.mp
      (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (M.nonneg 0) ![1, 7])).1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      map_one, Complex.conj_ofNat, one_mul, mul_one, Complex.add_re] at hquad
    norm_num at hquad
    have hsumM := congrArg (fun X : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ (X 1 1).re) M.sum_eq_one
    rw [Fin.sum_univ_two] at hsumM
    simp only [CStarMatrix.add_apply, CStarMatrix.one_apply, ↓reduceIte, Complex.add_re,
      Complex.one_re] at hsumM
    rw [channelDiscProb_qcChannelOfObservable]
    simp only [povmDiscProb, Ω, Fin.sum_univ_two, CStarMatrix.trace_stdBasis_mul]; linarith
  refine ⟨F, O, Ω, fun _ h ↦ h.1, ⟨_, he₀_mem⟩, fun _ hΦ _ hρ ↦ hΦ _ hρ, fun _ h ↦ h,
    ⟨Φ₀, hΦ₀_mem⟩, hsup_O, hqc_bound, ?_⟩
  rw [hsup_O]
  have hle49 : freeChannelSuccessProb Ω { Φ ∈ O | IsQuantumClassicalChannel Φ } ≤ 49 / 50 :=
    csSup_le ⟨_, ⟨Φ₀, hΦ₀_mem, rfl⟩⟩ (by rintro _ ⟨Φ, ⟨hO', hqc'⟩, rfl⟩; exact hqc_bound Φ hO' hqc')
  linarith

end QuantumClassical

/-! ### 4. Coherence manipulation in discrimination (IO, MIO, SIO, DIO) -/

section CoherenceQSD

variable {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n] [DecidableEq κ]

private lemma qcChannelOfObservable_kraus (E : QuantumObservable n κ)
    (R : κ → CStarMatrix n n ℂ) (hR : ∀ q, (R q).conjTranspose * R q = E q) :
    let e := Fintype.equivFin (κ × n)
    let K : Fin (Fintype.card (κ × n)) → CStarMatrix κ n ℂ := fun s ↦
      CStarMatrix.ofMatrix (Matrix.of fun r j ↦
        if r = (e.symm s).1 then R (e.symm s).1 (e.symm s).2 j else 0)
    (∀ X, qcChannelOfObservable E X = CStarMatrix.schrodingerKrausMap K X) ∧
      (∑ s, (K s).conjTranspose * K s = 1) ∧
      (∀ s i, dephasingChannel κ (K s * CStarMatrix.stdBasis i i * (K s).conjTranspose) =
        K s * CStarMatrix.stdBasis i i * (K s).conjTranspose) := by
  intro e K
  have hact (X : CStarMatrix n n ℂ) :
      qcChannelOfObservable E X = CStarMatrix.schrodingerKrausMap K X := by
    ext r₁ r₂; rw [qcChannelOfObservable_apply, CStarMatrix.schrodingerKrausMap_apply,
      CStarMatrix.sum_apply, CStarMatrix.sum_apply, ← e.sum_comp]
    simp only [Fintype.sum_prod_type]
    have hterm (q : κ) (a : n) :
        (K (e (q, a)) * X * (K (e (q, a))).conjTranspose) r₁ r₂ =
          if r₁ = q ∧ r₂ = q then (R q * X * (R q).conjTranspose) a a else 0 := by
      have hL (j : n) : (K (e (q, a)) * X) r₁ j = if r₁ = q then (R q * X) a j else 0 := by
        by_cases hr₁ : r₁ = q <;> simp [K, hr₁, CStarMatrix.mul_apply]
      rw [CStarMatrix.mul_apply]; simp_rw [hL, CStarMatrix.conjTranspose_apply]
      by_cases hr₁ : r₁ = q <;> by_cases hr₂ : r₂ = q <;>
        simp [K, hr₁, hr₂, CStarMatrix.mul_apply]
    simp_rw [hterm]
    by_cases hr : r₁ = r₂
    · subst hr; rw [Finset.sum_eq_single r₁, Finset.sum_eq_single r₁]
      · simp only [and_self, ↓reduceIte, CStarMatrix.smul_apply, CStarMatrix.stdBasis_apply,
          smul_eq_mul, mul_one]
        change CStarMatrix.trace (X * E r₁) = CStarMatrix.trace (R r₁ * X * (R r₁).conjTranspose)
        rw [CStarMatrix.trace_mul_cycle, CStarMatrix.trace_mul_comm, hR r₁]
      · intro q _ hqr; simp [Ne.symm hqr]
      · intro hm; exact (hm (Finset.mem_univ r₁)).elim
      · intro q _ hqr; simp [hqr]
      · intro hm; exact (hm (Finset.mem_univ r₁)).elim
    · have hlhs : ∑ j : κ, (CStarMatrix.trace (X * E j) • CStarMatrix.stdBasis j j) r₁ r₂ = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by by_cases hj : j = r₁ <;> [(subst hj; simp [hr]); simp [hj]]
      have hrhs : (∑ q : κ, ∑ a : n,
          if r₁ = q ∧ r₂ = q then (R q * X * (R q).conjTranspose) a a else 0) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          by_cases hq : r₁ = q <;> [(subst hq; simp [Ne.symm hr]); simp [hq]]
      rw [hlhs, hrhs]
  have hsum : ∑ s, (K s).conjTranspose * K s = 1 :=
    (QuantumInformation.isTracePreserving_schrodingerKrausMap_iff K).mp fun X ↦ by
      change CStarMatrix.trace (CStarMatrix.schrodingerKrausMap K X) = CStarMatrix.trace X
      rw [← hact X]; exact (qcChannelOfObservable E).trace_map X
  refine ⟨hact, hsum, fun s i ↦ ?_⟩
  rw [dephasingChannel_mul_stdBasis_mul_conjTranspose_eq_iff]; intro r₁ r₂ hne
  by_cases hr₁ : r₁ = (e.symm s).1
  · exact Or.inr (by simp [K, show r₂ ≠ (e.symm s).1 from hr₁ ▸ Ne.symm hne])
  · exact Or.inl (by simp [K, hr₁])

/-- Every quantum-classical channel `qcChannelOfObservable E` is an incoherent operation. -/
theorem isIO_qcChannelOfObservable (E : QuantumObservable n κ) :
    IsIO (qcChannelOfObservable E) := by
  have hR : ∀ q : κ, ∃ R : CStarMatrix n n ℂ, R.conjTranspose * R = E q := fun q ↦
    (CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (E.nonneg q)).imp fun R h ↦ h.symm
  choose R hR using hR
  obtain ⟨hact, hsum, hinc⟩ := qcChannelOfObservable_kraus E R hR
  exact ⟨Fintype.card (κ × n), _, hact, hsum, hinc⟩

/-- For an incoherent POVM `E`, `qcChannelOfObservable E` is a strictly incoherent operation. -/
theorem isSIO_qcChannelOfObservable_of_isIncoherentObservable
    {E : QuantumObservable n κ} (hE : IsIncoherentObservable E) :
    IsSIO (qcChannelOfObservable E) := by
  let R (q : κ) : CStarMatrix n n ℂ :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun i ↦ (Real.sqrt (E q i i).re : ℂ))
  have hR (q : κ) : (R q).conjTranspose * R q = E q := by
    ext i j; rw [← hE q, dephasingChannel_apply, CStarMatrix.mul_apply]
    by_cases hij : i = j
    · subst hij; rw [Finset.sum_eq_single i]
      · simp only [R, CStarMatrix.conjTranspose_apply, CStarMatrix.ofMatrix_apply,
          Matrix.diagonal_apply_eq, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (diag_re_nonneg_of_nonneg (E.nonneg q) i)]
        exact Complex.ext (by simp) (by simp [diag_im_eq_zero_of_nonneg (E.nonneg q) i])
      · intro k _ hki; simp [R, CStarMatrix.conjTranspose_apply, hki]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
    · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k = i <;>
        [(subst hki; simp [R, CStarMatrix.conjTranspose_apply, hij]);
         simp [R, CStarMatrix.conjTranspose_apply, hki]]
  obtain ⟨hact, hsum, hinc⟩ := qcChannelOfObservable_kraus E R hR
  refine ⟨Fintype.card (κ × n), _, hact, hsum, hinc, fun s r ↦ ?_⟩
  rw [dephasingChannel_conjTranspose_mul_stdBasis_mul_eq_iff]
  intro i₁ i₂ hne; set p := (Fintype.equivFin (κ × n)).symm s
  by_cases hr : r = p.1
  · by_cases hi₁ : p.2 = i₁
    · refine Or.inr ?_; simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, hr, ↓reduceIte, R]
      exact Matrix.diagonal_apply_ne _ (hi₁ ▸ hne)
    · refine Or.inl ?_; simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, hr, ↓reduceIte, R]
      exact Matrix.diagonal_apply_ne _ hi₁
  · refine Or.inl ?_; simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, ite_eq_right_iff]
    exact fun h ↦ absurd h hr

private lemma image_channelDiscProb_univ_subset_range_povm (Ω : StateEnsemble n κ) :
    channelDiscProb Ω '' Set.univ ⊆ Set.range (povmDiscProb Ω) := by
  rintro _ ⟨Φ, _, rfl⟩
  obtain ⟨E, hE⟩ := (isQuantumClassicalChannel_iff_dephasingChannel_comp
    ((dephasingChannel κ).comp Φ)).mpr
      (QuantumChannel.ext fun X ↦ by simp [QuantumChannel.comp_apply])
  exact ⟨E, by
    rw [← channelDiscProb_qcChannelOfObservable, ← hE, channelDiscProb_dephasingChannel_comp]⟩

private lemma range_povm_subset_image_isIO (Ω : StateEnsemble n κ) :
    Set.range (povmDiscProb Ω) ⊆ channelDiscProb Ω '' { Φ | IsIO Φ } := by
  rintro _ ⟨E, rfl⟩
  exact ⟨qcChannelOfObservable E, isIO_qcChannelOfObservable E,
    channelDiscProb_qcChannelOfObservable Ω E⟩

/-- Optimal channel discrimination probability over all channels equals `povmSuccessProb Ω`. -/
theorem channelSuccessProb_eq_povmSuccessProb (Ω : StateEnsemble n κ) :
    channelSuccessProb Ω = povmSuccessProb Ω :=
  congrArg sSup <| Set.Subset.antisymm (image_channelDiscProb_univ_subset_range_povm Ω) <|
    (range_povm_subset_image_isIO Ω).trans (Set.image_mono fun _ _ ↦ trivial)

/-- Incoherent operations achieve `povmSuccessProb Ω`. -/
theorem ioChannelSuccessProb_eq_povmSuccessProb (Ω : StateEnsemble n κ) :
    freeChannelSuccessProb Ω { Φ | IsIO Φ } = povmSuccessProb Ω :=
  congrArg sSup <| Set.Subset.antisymm
    ((Set.image_mono fun _ _ ↦ trivial).trans (image_channelDiscProb_univ_subset_range_povm Ω))
    (range_povm_subset_image_isIO Ω)

/-- Maximally incoherent operations achieve `povmSuccessProb Ω`. -/
theorem mioChannelSuccessProb_eq_povmSuccessProb (Ω : StateEnsemble n κ) :
    freeChannelSuccessProb Ω { Φ | IsMIO Φ } = povmSuccessProb Ω :=
  congrArg sSup <| Set.Subset.antisymm
    ((Set.image_mono fun _ _ ↦ trivial).trans (image_channelDiscProb_univ_subset_range_povm Ω))
    ((range_povm_subset_image_isIO Ω).trans
      (Set.image_mono (f := channelDiscProb Ω) fun _ h ↦ IsIO.isMIO h))

/-- Bipartite unrestricted channel discrimination probability equals `povmSuccessProb Ω`. -/
theorem bipartiteChannelSuccessProb_eq_povmSuccessProb (Ω : StateEnsemble n κ) :
    bipartiteChannelSuccessProb Ω = povmSuccessProb Ω :=
  (bipartiteChannelSuccessProb_eq_channelSuccessProb Ω).trans
    (channelSuccessProb_eq_povmSuccessProb Ω)

/-- Bipartite IO channel discrimination probability equals `povmSuccessProb Ω`. -/
theorem bipartiteIoChannelSuccessProb_eq_povmSuccessProb (Ω : StateEnsemble n κ) :
    bipartiteFreeChannelSuccessProb Ω { Φ | IsIO Φ } = povmSuccessProb Ω :=
  (bipartiteIoChannelSuccessProb_eq_ioChannelSuccessProb Ω).trans
    (ioChannelSuccessProb_eq_povmSuccessProb Ω)

/-- Bipartite MIO channel discrimination probability equals `povmSuccessProb Ω`. -/
theorem bipartiteMioChannelSuccessProb_eq_povmSuccessProb (Ω : StateEnsemble n κ) :
    bipartiteFreeChannelSuccessProb Ω { Φ | IsMIO Φ } = povmSuccessProb Ω :=
  (bipartiteMioChannelSuccessProb_eq_mioChannelSuccessProb Ω).trans
    (mioChannelSuccessProb_eq_povmSuccessProb Ω)

/-- Attainment of `povmSuccessProb Ω` by a bipartite IO (and hence MIO) discrimination channel. -/
theorem exists_bipartite_isIO_eq_povmSuccessProb (Ω : StateEnsemble n κ) :
    ∃ Φ : QuantumChannel n (κ × n), IsIO Φ ∧ bipartiteChannelDiscProb Ω Φ = povmSuccessProb Ω := by
  obtain ⟨i₀⟩ := Ω.nonempty_sys; obtain ⟨E, hE⟩ := exists_povm_eq_povmSuccessProb Ω
  refine ⟨(appendBasisChannel κ n i₀).comp (qcChannelOfObservable E),
    (isSIO_appendBasisChannel κ n i₀).isIO.comp (isIO_qcChannelOfObservable E), ?_⟩
  have hcomp : (QuantumChannel.partialTraceRight κ n).comp
      ((appendBasisChannel κ n i₀).comp (qcChannelOfObservable E)) = qcChannelOfObservable E :=
    QuantumChannel.ext fun X ↦ DFunLike.congr_fun
      (partialTraceRight_comp_appendBasisChannel κ n i₀) (qcChannelOfObservable E X)
  rw [← channelDiscProb_partialTraceRight_comp, hcomp, channelDiscProb_qcChannelOfObservable, hE]

private lemma image_isDIO_subset_incoherentPovm (Ω : StateEnsemble n κ) :
    channelDiscProb Ω '' { Φ | IsDIO Φ } ⊆
      { p : ℝ | ∃ E : QuantumObservable n κ, IsIncoherentObservable E ∧ p = povmDiscProb Ω E } := by
  rintro _ ⟨Φ, hΦ, rfl⟩
  let E : QuantumObservable n κ :=
    QuantumObservable.mk (fun q ↦ dephasingChannel n (Φ.toCP.dual (CStarMatrix.stdBasis q q)))
      (fun q ↦ _root_.map_nonneg (dephasingChannel n)
        (_root_.map_nonneg Φ.toCP.dual (CStarMatrix.stdBasis_diag_nonneg q)))
      (by rw [← map_sum, ← map_sum, ← CStarMatrix.one_eq_sum_stdBasis, Φ.dual_one]
          ext a b; by_cases hab : a = b <;>
            simp [dephasingChannel_apply, CStarMatrix.one_apply, hab])
  refine ⟨E, fun _ ↦ dephasingChannel_dephasingChannel _, ?_⟩
  dsimp [channelDiscProb, povmDiscProb]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (Ω.prob j * Complex.re ·) ?_
  simp only [E, QuantumObservable.mk_apply]
  rw [trace_mul_dephasingChannel, CompletelyPositiveMap.trace_mul_dual, QuantumChannel.toCP_apply,
    ← hΦ.dephasingChannel_apply, ← trace_mul_dephasingChannel, dephasingChannel_stdBasis]
  simp only [↓reduceIte]

private lemma incoherentPovm_subset_image_isSIO (Ω : StateEnsemble n κ) :
    { p : ℝ | ∃ E : QuantumObservable n κ, IsIncoherentObservable E ∧ p = povmDiscProb Ω E } ⊆
      channelDiscProb Ω '' { Φ | IsSIO Φ } := by
  rintro _ ⟨E, hE, rfl⟩
  exact ⟨qcChannelOfObservable E, isSIO_qcChannelOfObservable_of_isIncoherentObservable hE,
    channelDiscProb_qcChannelOfObservable Ω E⟩

/-- Strictly incoherent operations achieve `incoherentPovmSuccessProb Ω`. -/
theorem sioChannelSuccessProb_eq_incoherentPovmSuccessProb (Ω : StateEnsemble n κ) :
    freeChannelSuccessProb Ω { Φ | IsSIO Φ } = incoherentPovmSuccessProb Ω :=
  congrArg sSup <| Set.Subset.antisymm
    ((Set.image_mono (f := channelDiscProb Ω) fun _ h ↦ IsSIO.isDIO h).trans
      (image_isDIO_subset_incoherentPovm Ω))
    (incoherentPovm_subset_image_isSIO Ω)

/-- Dephasing-covariant incoherent operations achieve `incoherentPovmSuccessProb Ω`. -/
theorem dioChannelSuccessProb_eq_incoherentPovmSuccessProb (Ω : StateEnsemble n κ) :
    freeChannelSuccessProb Ω { Φ | IsDIO Φ } = incoherentPovmSuccessProb Ω :=
  congrArg sSup <| Set.Subset.antisymm (image_isDIO_subset_incoherentPovm Ω) <|
    (incoherentPovm_subset_image_isSIO Ω).trans
      (Set.image_mono (f := channelDiscProb Ω) fun _ h ↦ IsSIO.isDIO h)

/-- Bipartite SIO channel discrimination probability equals `incoherentPovmSuccessProb Ω`. -/
theorem bipartiteSioChannelSuccessProb_eq_incoherentPovmSuccessProb (Ω : StateEnsemble n κ) :
    bipartiteFreeChannelSuccessProb Ω { Φ | IsSIO Φ } = incoherentPovmSuccessProb Ω :=
  (bipartiteSioChannelSuccessProb_eq_sioChannelSuccessProb Ω).trans
    (sioChannelSuccessProb_eq_incoherentPovmSuccessProb Ω)

/-- Bipartite DIO channel discrimination probability equals `incoherentPovmSuccessProb Ω`. -/
theorem bipartiteDioChannelSuccessProb_eq_incoherentPovmSuccessProb (Ω : StateEnsemble n κ) :
    bipartiteFreeChannelSuccessProb Ω { Φ | IsDIO Φ } = incoherentPovmSuccessProb Ω :=
  (bipartiteDioChannelSuccessProb_eq_dioChannelSuccessProb Ω).trans
    (dioChannelSuccessProb_eq_incoherentPovmSuccessProb Ω)

end CoherenceQSD

end Papers.arxiv_2404_14323
