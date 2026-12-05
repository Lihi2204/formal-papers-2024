module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Collet, Servet Martínez, "Maxentropy
   completion and properties of some partially defined Stationary Markov chains",
   arXiv:2402.14019, https://arxiv.org/abs/2402.14019. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovShift
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Basic

/-!
# Partially Defined Stationary Markov Chains: Core Definitions and Identities

Core definitions, block decompositions, stationarity and labyrinth hypotheses `(H1)`, `(H2)`,
`(H3)`, entropy decompositions, and the visible-process non-POMP observation from Section 2 of
Pierre Collet and Servet Martínez, *"Maxentropy completion and properties of some partially defined
Stationary Markov chains"* (`arXiv:2402.14019`).

## Main declarations

* `Papers.arxiv_2402_14019.blockII`, `blockIE`, `blockEI`, `blockEE`: restricted transition
  submatrices on visible states `I` and labyrinth states `E`.
* `Papers.arxiv_2402_14019.piMassI`, `piMassE`, `piHatI`, `piHatE`, `piHat`,
  `rescaledLabyrinthMatrix`: total weights, normalized conditional distributions, and
  $\widehat{P} = \pi(\mathcal{E})^{-1} P_{\mathcal{E}\times\mathcal{E}}$.
* `Papers.arxiv_2402_14019.SatisfiesH1`, `SatisfiesH2`, `SatisfiesH3`, `LabyrinthFeasible`:
  the structural hypotheses and linear feasibility constraints on the labyrinth.
* `Papers.arxiv_2402_14019.piI_vecMul_blockII_eq`, `blockEE_rowSum_eq`,
  `piE_eq_inv_piMassI_mul`: Equations (2), (3), and (4) deduced from stationarity and `(H1)`–`(H2)`.
* `Papers.arxiv_2402_14019.labyrinthEntropy`, `chainEntropy_eq_decomp`,
  `labyrinthEntropy_eq_chainEntropy_rescaled`, `chainEntropy_le_iff_labyrinthEntropy_le`,
  `counterexample_rescaled_entropy_source_sign`: entropy rate decomposition (Equation (5)) using
  `InformationTheory.markovEntropyRate`, reduction to maximizing $H'$, and the Section 3.2
  rescaling identity (with sign correction).
* `Papers.arxiv_2402_14019.visibleProcess`, `visibleProcess_ne_none_of_prev_inl`,
  `stationary_three_step_labyrinth_prob`: Remark 2.1 showing that the visible process is not a
  Hidden Markov / POMP model.

## Source correspondence

* Section 2, Remark 2.1, hypotheses `(H1)` and `(H2)`,
  Equations (2)–(5), and the
  rescaled entropy identity in Section 3.2.

## Formalization Notes

* In Section 3.2 (`obsres6.7.tex`, line 742), the rescaled labyrinth entropy identity is written
  with flipped signs as $H'(P_{\mathcal{E}\times\mathcal{E}}) = -\pi(\mathcal{E})^2 h(Z) +
  \pi(\mathcal{E})^2 \log(\pi(\mathcal{E}))$; expanding $h(Z) = -\sum_{d,e} \widehat{\pi}(d)
  \widehat{P}(d,e) \log \widehat{P}(d,e)$ yields $+\pi(\mathcal{E})^2 h(Z) -
  \pi(\mathcal{E})^2 \log(\pi(\mathcal{E}))$ (`labyrinthEntropy_eq_chainEntropy_rescaled`,
  refuted as written by `counterexample_rescaled_entropy_source_sign`).
-/

public section

namespace Papers.arxiv_2402_14019

open InformationTheory ProbabilityTheory

section BlocksAndMarginals

variable {I E : Type*}

/-- Restricted transition submatrix $P_{I \times I}$ on visible states. -/
@[expose] def blockII (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) : Matrix I I ℝ :=
  fun i j ↦ P (.inl i) (.inl j)

theorem blockII_def (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) :
    blockII P = fun i j ↦ P (.inl i) (.inl j) := rfl

@[simp]
theorem blockII_apply (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) (i j : I) :
    blockII P i j = P (.inl i) (.inl j) := rfl

/-- Restricted transition submatrix $P_{I \times \mathcal{E}}$ from visible to labyrinth states. -/
@[expose] def blockIE (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) : Matrix I E ℝ :=
  fun i d ↦ P (.inl i) (.inr d)

theorem blockIE_def (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) :
    blockIE P = fun i d ↦ P (.inl i) (.inr d) := rfl

@[simp]
theorem blockIE_apply (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) (i : I) (d : E) :
    blockIE P i d = P (.inl i) (.inr d) := rfl

/-- Restricted transition submatrix $P_{\mathcal{E} \times I}$ from labyrinth to visible states. -/
@[expose] def blockEI (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) : Matrix E I ℝ :=
  fun d i ↦ P (.inr d) (.inl i)

theorem blockEI_def (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) :
    blockEI P = fun d i ↦ P (.inr d) (.inl i) := rfl

@[simp]
theorem blockEI_apply (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) (d : E) (i : I) :
    blockEI P d i = P (.inr d) (.inl i) := rfl

/-- Restricted transition submatrix $P_{\mathcal{E} \times \mathcal{E}}$ inside the labyrinth. -/
@[expose] def blockEE (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) : Matrix E E ℝ :=
  fun d e ↦ P (.inr d) (.inr e)

theorem blockEE_def (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) :
    blockEE P = fun d e ↦ P (.inr d) (.inr e) := rfl

@[simp]
theorem blockEE_apply (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) (d e : E) :
    blockEE P d e = P (.inr d) (.inr e) := rfl

/-- Restriction $\pi_I$ of a weight vector $\pi$ on $I \sqcup \mathcal{E}$ to $I$. -/
@[expose] def piI (pi : I ⊕ E → ℝ) : I → ℝ := fun i ↦ pi (.inl i)

theorem piI_def (pi : I ⊕ E → ℝ) : piI pi = fun i ↦ pi (.inl i) := rfl

@[simp]
theorem piI_apply (pi : I ⊕ E → ℝ) (i : I) : piI pi i = pi (.inl i) := rfl

/-- Restriction $\pi_{\mathcal{E}}$ of a weight vector $\pi$ on $I \sqcup \mathcal{E}$ to
$\mathcal{E}$. -/
@[expose] def piE (pi : I ⊕ E → ℝ) : E → ℝ := fun d ↦ pi (.inr d)

theorem piE_def (pi : I ⊕ E → ℝ) : piE pi = fun d ↦ pi (.inr d) := rfl

@[simp]
theorem piE_apply (pi : I ⊕ E → ℝ) (d : E) : piE pi d = pi (.inr d) := rfl

/-- Total stationary mass $\pi(I) = \sum_{i \in I} \pi(i)$ on visible states. -/
@[expose] def piMassI [Fintype I] (pi : I ⊕ E → ℝ) : ℝ := ∑ i : I, pi (.inl i)

theorem piMassI_def [Fintype I] (pi : I ⊕ E → ℝ) :
    piMassI pi = ∑ i : I, pi (.inl i) := rfl

/-- Total stationary mass $\pi(\mathcal{E}) = \sum_{d \in \mathcal{E}} \pi(d)$ on labyrinth
states. -/
@[expose] def piMassE [Fintype E] (pi : I ⊕ E → ℝ) : ℝ := ∑ d : E, pi (.inr d)

theorem piMassE_def [Fintype E] (pi : I ⊕ E → ℝ) :
    piMassE pi = ∑ d : E, pi (.inr d) := rfl

/-- Normalized stationary vector $\widehat{\pi}_I = \pi(I)^{-1} \pi_I$ on visible states. -/
@[expose] noncomputable def piHatI [Fintype I] (pi : I ⊕ E → ℝ) : I → ℝ :=
  fun i ↦ (piMassI pi)⁻¹ * pi (.inl i)

theorem piHatI_def [Fintype I] (pi : I ⊕ E → ℝ) :
    piHatI pi = fun i ↦ (piMassI pi)⁻¹ * pi (.inl i) := rfl

@[simp]
theorem piHatI_apply [Fintype I] (pi : I ⊕ E → ℝ) (i : I) :
    piHatI pi i = (piMassI pi)⁻¹ * pi (.inl i) := rfl

/-- Normalized stationary vector $\widehat{\pi}_{\mathcal{E}} = \pi(\mathcal{E})^{-1}
\pi_{\mathcal{E}}$ on labyrinth states. -/
@[expose] noncomputable def piHatE [Fintype E] (pi : I ⊕ E → ℝ) : E → ℝ :=
  fun d ↦ (piMassE pi)⁻¹ * pi (.inr d)

theorem piHatE_def [Fintype E] (pi : I ⊕ E → ℝ) :
    piHatE pi = fun d ↦ (piMassE pi)⁻¹ * pi (.inr d) := rfl

@[simp]
theorem piHatE_apply [Fintype E] (pi : I ⊕ E → ℝ) (d : E) :
    piHatE pi d = (piMassE pi)⁻¹ * pi (.inr d) := rfl

/-- Piece-wise normalized vector $\widehat{\pi}$ equal to $\widehat{\pi}_I$ on $I$ and
$\widehat{\pi}_{\mathcal{E}}$ on $\mathcal{E}$. -/
@[expose] noncomputable def piHat [Fintype I] [Fintype E] (pi : I ⊕ E → ℝ) : I ⊕ E → ℝ :=
  Sum.elim (piHatI pi) (piHatE pi)

theorem piHat_def [Fintype I] [Fintype E] (pi : I ⊕ E → ℝ) :
    piHat pi = Sum.elim (piHatI pi) (piHatE pi) := rfl

@[simp]
theorem piHat_inl [Fintype I] [Fintype E] (pi : I ⊕ E → ℝ) (i : I) :
    piHat pi (.inl i) = piHatI pi i := rfl

@[simp]
theorem piHat_inr [Fintype I] [Fintype E] (pi : I ⊕ E → ℝ) (d : E) :
    piHat pi (.inr d) = piHatE pi d := rfl

/-- Rescaled labyrinth transition matrix $\widehat{P} = \pi(\mathcal{E})^{-1}
P_{\mathcal{E} \times \mathcal{E}}$. -/
@[expose] noncomputable def rescaledLabyrinthMatrix [Fintype E] (P : Matrix (I ⊕ E) (I ⊕ E) ℝ)
    (pi : I ⊕ E → ℝ) : Matrix E E ℝ :=
  (piMassE pi)⁻¹ • blockEE P

theorem rescaledLabyrinthMatrix_def [Fintype E] (P : Matrix (I ⊕ E) (I ⊕ E) ℝ)
    (pi : I ⊕ E → ℝ) :
    rescaledLabyrinthMatrix P pi = (piMassE pi)⁻¹ • blockEE P := rfl

@[simp]
theorem rescaledLabyrinthMatrix_apply [Fintype E] (P : Matrix (I ⊕ E) (I ⊕ E) ℝ)
    (pi : I ⊕ E → ℝ) (d e : E) :
    rescaledLabyrinthMatrix P pi d e = (piMassE pi)⁻¹ * P (.inr d) (.inr e) := rfl

end BlocksAndMarginals

section Hypotheses

/-- Strictly positive probability vector (`∀ a, 0 < pi a` and `∑ a, pi a = 1`). -/
@[expose] def IsPositiveDist {α : Type*} [Fintype α] (pi : α → ℝ) : Prop :=
  (∀ a, 0 < pi a) ∧ ∑ a, pi a = 1

theorem isPositiveDist_iff {α : Type*} [Fintype α] (pi : α → ℝ) :
    IsPositiveDist pi ↔ (∀ a, 0 < pi a) ∧ ∑ a, pi a = 1 := Iff.rfl

theorem IsPositiveDist.isProbDist {α : Type*} [Fintype α] {pi : α → ℝ}
    (h : IsPositiveDist pi) : IsProbDist pi :=
  ⟨fun a ↦ (h.1 a).le, h.2⟩

/-- Hypothesis `(H1)`: transitions emerging from the labyrinth $\mathcal{E}$ to visible states
$I$ always follow $\pi_I$, i.e. $P_{\mathcal{E} \times I} = \mathbf{1}_{\mathcal{E}} \pi_I^t$. -/
@[expose] def SatisfiesH1 {I E : Type*} (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) (pi : I ⊕ E → ℝ) : Prop :=
  ∀ (d : E) (i : I), P (.inr d) (.inl i) = pi (.inl i)

theorem satisfiesH1_iff {I E : Type*} (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) (pi : I ⊕ E → ℝ) :
    SatisfiesH1 P pi ↔ ∀ (d : E) (i : I), P (.inr d) (.inl i) = pi (.inl i) := Iff.rfl

/-- Hypothesis `(H2)`: $\pi_{\mathcal{E}}$ is a left Perron–Frobenius eigenvector of
$P_{\mathcal{E} \times \mathcal{E}}$ with eigenvalue $\pi(\mathcal{E})$, i.e.
$\pi(\mathcal{E}) \pi_{\mathcal{E}}^t = \pi_{\mathcal{E}}^t P_{\mathcal{E} \times \mathcal{E}}$. -/
@[expose] def SatisfiesH2 {I E : Type*} [Fintype E] (P : Matrix (I ⊕ E) (I ⊕ E) ℝ)
    (pi : I ⊕ E → ℝ) : Prop :=
  ∀ e : E, ∑ d : E, pi (.inr d) * P (.inr d) (.inr e) = piMassE pi * pi (.inr e)

theorem satisfiesH2_iff {I E : Type*} [Fintype E] (P : Matrix (I ⊕ E) (I ⊕ E) ℝ)
    (pi : I ⊕ E → ℝ) :
    SatisfiesH2 P pi ↔
      ∀ e : E, ∑ d : E, pi (.inr d) * P (.inr d) (.inr e) = piMassE pi * pi (.inr e) := Iff.rfl

/-- Hypothesis `(H3)`: forbidden communications `L d e = 0` must have zero transition probability
$\widehat{P}(d, e) = 0$. -/
@[expose] def SatisfiesH3 {E : Type*} (L : Matrix E E ℝ) (PHat : Matrix E E ℝ) : Prop :=
  ∀ d e, L d e = 0 → PHat d e = 0

theorem satisfiesH3_iff {E : Type*} (L : Matrix E E ℝ) (PHat : Matrix E E ℝ) :
    SatisfiesH3 L PHat ↔ ∀ d e, L d e = 0 → PHat d e = 0 := Iff.rfl

/-- Linear feasibility conditions (11), (12), and `(H3)` for a rescaled labyrinth transition
matrix $\widehat{P}$ with stationary distribution $\widehat{\pi}_{\mathcal{E}}$ and
communication matrix $L$. -/
@[expose] def LabyrinthFeasible {E : Type*} [Fintype E] (L : Matrix E E ℝ) (piHatE : E → ℝ)
    (PHat : Matrix E E ℝ) : Prop :=
  (∀ d e, 0 ≤ PHat d e) ∧
    (∀ d, ∑ e, PHat d e = 1) ∧
    (∀ e, ∑ d, piHatE d * PHat d e = piHatE e) ∧
    SatisfiesH3 L PHat

theorem labyrinthFeasible_iff {E : Type*} [Fintype E] (L : Matrix E E ℝ) (piHatE : E → ℝ)
    (PHat : Matrix E E ℝ) :
    LabyrinthFeasible L piHatE PHat ↔
      (∀ d e, 0 ≤ PHat d e) ∧
        (∀ d, ∑ e, PHat d e = 1) ∧
        (∀ e, ∑ d, piHatE d * PHat d e = piHatE e) ∧
        SatisfiesH3 L PHat := Iff.rfl

end Hypotheses

section MassAndIdentities

variable {I E : Type*}

theorem piMassI_add_piMassE [Fintype I] [Fintype E] (pi : I ⊕ E → ℝ) :
    piMassI pi + piMassE pi = ∑ a : I ⊕ E, pi a := by
  rw [piMassI_def, piMassE_def, Fintype.sum_sum_type]

theorem piMassI_add_piMassE_eq_one [Fintype I] [Fintype E] {pi : I ⊕ E → ℝ}
    (hpi : IsProbDist pi) :
    piMassI pi + piMassE pi = 1 := by
  rw [piMassI_add_piMassE, hpi.2]

theorem piMassI_pos [Fintype I] [Nonempty I] {pi : I ⊕ E → ℝ} (hpi : ∀ a, 0 < pi a) :
    0 < piMassI pi := by
  rw [piMassI_def]
  exact Finset.sum_pos (fun i _ ↦ hpi (.inl i)) Finset.univ_nonempty

theorem piMassE_pos [Fintype E] [Nonempty E] {pi : I ⊕ E → ℝ} (hpi : ∀ a, 0 < pi a) :
    0 < piMassE pi := by
  rw [piMassE_def]
  exact Finset.sum_pos (fun d _ ↦ hpi (.inr d)) Finset.univ_nonempty

theorem piMassI_lt_one [Fintype I] [Fintype E] [Nonempty E] {pi : I ⊕ E → ℝ}
    (hpi : IsPositiveDist pi) :
    piMassI pi < 1 := by
  have hsum := piMassI_add_piMassE_eq_one hpi.isProbDist
  have hE := piMassE_pos hpi.1
  linarith

theorem piMassE_lt_one [Fintype I] [Fintype E] [Nonempty I] {pi : I ⊕ E → ℝ}
    (hpi : IsPositiveDist pi) :
    piMassE pi < 1 := by
  have hsum := piMassI_add_piMassE_eq_one hpi.isProbDist
  have hI := piMassI_pos hpi.1
  linarith

theorem piHatI_isPositiveDist [Fintype I] [Nonempty I] {pi : I ⊕ E → ℝ} (hpi : ∀ a, 0 < pi a) :
    IsPositiveDist (piHatI pi) := by
  have hI : 0 < piMassI pi := piMassI_pos hpi
  refine ⟨fun i ↦ mul_pos (inv_pos.mpr hI) (hpi (.inl i)), ?_⟩
  simp only [piHatI_apply, ← Finset.mul_sum, ← piMassI_def]
  exact inv_mul_cancel₀ hI.ne'

theorem piHatE_isPositiveDist [Fintype E] [Nonempty E] {pi : I ⊕ E → ℝ} (hpi : ∀ a, 0 < pi a) :
    IsPositiveDist (piHatE pi) := by
  have hE : 0 < piMassE pi := piMassE_pos hpi
  refine ⟨fun d ↦ mul_pos (inv_pos.mpr hE) (hpi (.inr d)), ?_⟩
  simp only [piHatE_apply, ← Finset.mul_sum, ← piMassE_def]
  exact inv_mul_cancel₀ hE.ne'

/-- Convex decomposition $\pi = \pi(I)\widehat{\pi}_I + \pi(\mathcal{E})\widehat{\pi}_{\mathcal{E}}$
when zero-extended to $I \sqcup \mathcal{E}$. -/
theorem pi_eq_piMass_mul_piHat [Fintype I] [Fintype E] {pi : I ⊕ E → ℝ}
    (hI : piMassI pi ≠ 0) (hE : piMassE pi ≠ 0) (a : I ⊕ E) :
    pi a =
      piMassI pi * Sum.elim (piHatI pi) (fun _ : E ↦ (0 : ℝ)) a +
        piMassE pi * Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi) a := by
  cases a with
  | inl i => simp [mul_inv_cancel_left₀ hI]
  | inr d => simp [mul_inv_cancel_left₀ hE]

/-- Equation (2): under stationarity and `(H1)`, $\pi_I^t P_{I \times I} =
\pi(I) \pi_I^t$. -/
theorem piI_vecMul_blockII_eq [Fintype I] [Fintype E] {P : Matrix (I ⊕ E) (I ⊕ E) ℝ}
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsProbDist pi)
    (hH1 : SatisfiesH1 P pi) (j : I) :
    ∑ i : I, pi (.inl i) * blockII P i j = piMassI pi * pi (.inl j) := by
  have hst := congr_fun hstat (.inl j)
  change ∑ a : I ⊕ E, pi a * P a (.inl j) = pi (.inl j) at hst
  rw [Fintype.sum_sum_type] at hst
  have hE_term : ∑ d : E, pi (.inr d) * P (.inr d) (.inl j) = piMassE pi * pi (.inl j) := by
    simp only [hH1 _ j, ← Finset.sum_mul, piMassE_def]
  rw [hE_term] at hst
  have hmass : piMassI pi + piMassE pi = 1 := piMassI_add_piMassE_eq_one hpi
  have hsplit : pi (.inl j) = piMassI pi * pi (.inl j) + piMassE pi * pi (.inl j) := by
    rw [← add_mul, hmass, one_mul]
  simp only [blockII_apply]
  linarith

/-- Equation (3): under row-stochasticity of $P$ and `(H1)`, every row of
$P_{\mathcal{E} \times \mathcal{E}}$ sums to $\pi(\mathcal{E})$. -/
theorem blockEE_rowSum_eq [Fintype I] [Fintype E] {P : Matrix (I ⊕ E) (I ⊕ E) ℝ}
    {pi : I ⊕ E → ℝ} (hP : IsStochasticMatrix P) (hpi : IsProbDist pi)
    (hH1 : SatisfiesH1 P pi) (d : E) :
    ∑ e : E, blockEE P d e = piMassE pi := by
  have hrow := hP.2 (.inr d)
  rw [Fintype.sum_sum_type] at hrow
  have hI_term : ∑ i : I, P (.inr d) (.inl i) = piMassI pi := by
    simp only [hH1 d, piMassI_def]
  rw [hI_term] at hrow
  have hmass : piMassI pi + piMassE pi = 1 := piMassI_add_piMassE_eq_one hpi
  simp only [blockEE_apply]
  linarith

/-- Under row-stochasticity of $P$, `(H1)`, and $\pi(\mathcal{E}) > 0$, the rescaled labyrinth
matrix $\widehat{P} = \pi(\mathcal{E})^{-1} P_{\mathcal{E} \times \mathcal{E}}$ is
row-stochastic. -/
theorem rescaledLabyrinthMatrix_isRowStochasticMatrix [Fintype I] [Fintype E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ} (hP : IsStochasticMatrix P)
    (hpi : IsProbDist pi) (hH1 : SatisfiesH1 P pi) (hE : 0 < piMassE pi) :
    IsStochasticMatrix (rescaledLabyrinthMatrix P pi) := by
  refine ⟨fun d e ↦ mul_nonneg (inv_nonneg.mpr hE.le) (hP.1 (.inr d) (.inr e)), fun d ↦ ?_⟩
  simp only [rescaledLabyrinthMatrix_apply, ← Finset.mul_sum]
  have hrow := blockEE_rowSum_eq hP hpi hH1 d
  simp only [blockEE_apply] at hrow
  rw [hrow, inv_mul_cancel₀ hE.ne']

/-- Hypothesis `(H2)` is equivalent to $\widehat{\pi}_{\mathcal{E}}$ being stationary for
$\widehat{P} = \pi(\mathcal{E})^{-1} P_{\mathcal{E} \times \mathcal{E}}$ when
$\pi(\mathcal{E}) \neq 0$. -/
theorem satisfiesH2_iff_stationary_rescaled [Fintype E] {P : Matrix (I ⊕ E) (I ⊕ E) ℝ}
    {pi : I ⊕ E → ℝ} (hE : piMassE pi ≠ 0) :
    SatisfiesH2 P pi ↔
      IsStationaryMeasure (rescaledLabyrinthMatrix P pi) (piHatE pi) := by
  constructor
  · intro hH2
    ext e
    change ∑ d : E, piHatE pi d * rescaledLabyrinthMatrix P pi d e = piHatE pi e
    simp only [piHatE_apply, rescaledLabyrinthMatrix_apply]
    calc
      ∑ d : E, (piMassE pi)⁻¹ * pi (.inr d) * ((piMassE pi)⁻¹ * P (.inr d) (.inr e))
        = (piMassE pi)⁻¹ * ((piMassE pi)⁻¹ *
            ∑ d : E, pi (.inr d) * P (.inr d) (.inr e)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ by ring
      _ = (piMassE pi)⁻¹ * ((piMassE pi)⁻¹ * (piMassE pi * pi (.inr e))) := by rw [hH2 e]
      _ = (piMassE pi)⁻¹ * pi (.inr e) := by rw [inv_mul_cancel_left₀ hE]
  · intro hstat e
    have h1 := congr_fun hstat e
    change ∑ d : E, piHatE pi d * rescaledLabyrinthMatrix P pi d e = piHatE pi e at h1
    simp only [piHatE_apply, rescaledLabyrinthMatrix_apply] at h1
    have h2 : (piMassE pi)⁻¹ * ((piMassE pi)⁻¹ *
        ∑ d : E, pi (.inr d) * P (.inr d) (.inr e)) = (piMassE pi)⁻¹ * pi (.inr e) := by
      rw [← h1, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    have h3 : (piMassE pi)⁻¹ * ∑ d : E, pi (.inr d) * P (.inr d) (.inr e) = pi (.inr e) :=
      mul_left_cancel₀ (inv_ne_zero hE) h2
    calc
      ∑ d : E, pi (.inr d) * P (.inr d) (.inr e)
        = piMassE pi * ((piMassE pi)⁻¹ * ∑ d : E, pi (.inr d) * P (.inr d) (.inr e)) := by
          rw [mul_inv_cancel_left₀ hE]
      _ = piMassE pi * pi (.inr e) := by rw [h3]

/-- Equation (4) in cleared-denominator form: under stationarity and `(H2)`,
$\pi(I) \pi_{\mathcal{E}} = \pi_I^t P_{I \times \mathcal{E}}$. -/
theorem piMassI_mul_piE_eq [Fintype I] [Fintype E] {P : Matrix (I ⊕ E) (I ⊕ E) ℝ}
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsProbDist pi)
    (hH2 : SatisfiesH2 P pi) (e : E) :
    piMassI pi * pi (.inr e) = ∑ i : I, pi (.inl i) * blockIE P i e := by
  have hst := congr_fun hstat (.inr e)
  change ∑ a : I ⊕ E, pi a * P a (.inr e) = pi (.inr e) at hst
  rw [Fintype.sum_sum_type, hH2 e] at hst
  have hmass : piMassI pi + piMassE pi = 1 := piMassI_add_piMassE_eq_one hpi
  have hsplit : pi (.inr e) = piMassI pi * pi (.inr e) + piMassE pi * pi (.inr e) := by
    rw [← add_mul, hmass, one_mul]
  simp only [blockIE_apply]
  linarith

/-- Equation (4): $\pi_{\mathcal{E}} = \pi(I)^{-1} \pi_I^t P_{I \times \mathcal{E}}$
when $\pi(I) \neq 0$. -/
theorem piE_eq_inv_piMassI_mul [Fintype I] [Fintype E] {P : Matrix (I ⊕ E) (I ⊕ E) ℝ}
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsProbDist pi)
    (hH2 : SatisfiesH2 P pi) (hI : piMassI pi ≠ 0) (e : E) :
    pi (.inr e) = (piMassI pi)⁻¹ * ∑ i : I, pi (.inl i) * blockIE P i e := by
  rw [← piMassI_mul_piE_eq hstat hpi hH2 e, inv_mul_cancel_left₀ hI]

end MassAndIdentities

section Entropy

variable {I E : Type*}

/-- Visible-state contribution to the total entropy rate in Equation (5). -/
@[expose] noncomputable def visibleEntropy [Fintype I] [Fintype E]
    (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) (pi : I ⊕ E → ℝ) : ℝ :=
  -∑ i : I, pi (.inl i) * ∑ b : I ⊕ E, P (.inl i) b * Real.log (P (.inl i) b)

theorem visibleEntropy_def [Fintype I] [Fintype E] (P : Matrix (I ⊕ E) (I ⊕ E) ℝ)
    (pi : I ⊕ E → ℝ) :
    visibleEntropy P pi =
      -∑ i : I, pi (.inl i) * ∑ b : I ⊕ E, P (.inl i) b * Real.log (P (.inl i) b) := rfl

/-- Reduced labyrinth entropy objective
$H'(P_{\mathcal{E} \times \mathcal{E}}) = -\sum_{d \in \mathcal{E}} \pi(d)
\sum_{e \in \mathcal{E}} P_{\mathcal{E}\times\mathcal{E}}(d, e)
\log P_{\mathcal{E}\times\mathcal{E}}(d, e)$. -/
@[expose] noncomputable def labyrinthEntropy [Fintype E] (P_EE : Matrix E E ℝ)
    (pi : I ⊕ E → ℝ) : ℝ :=
  -∑ d : E, pi (.inr d) * ∑ e : E, P_EE d e * Real.log (P_EE d e)

theorem labyrinthEntropy_def [Fintype E] (P_EE : Matrix E E ℝ) (pi : I ⊕ E → ℝ) :
    labyrinthEntropy P_EE pi =
      -∑ d : E, pi (.inr d) * ∑ e : E, P_EE d e * Real.log (P_EE d e) := rfl

/-- Equation (5): under `(H1)`, the total entropy rate $h(X)$ decomposes into
visible transitions, emergence entropy $-\pi(\mathcal{E})\sum_{j \in I} \pi(j)\log \pi(j)$, and
the labyrinth objective $H'(P_{\mathcal{E} \times \mathcal{E}})$. -/
theorem chainEntropy_eq_decomp [Fintype I] [Fintype E] {P : Matrix (I ⊕ E) (I ⊕ E) ℝ}
    {pi : I ⊕ E → ℝ} (hH1 : SatisfiesH1 P pi) :
    markovEntropyRate pi P =
      visibleEntropy P pi -
        piMassE pi * ∑ j : I, pi (.inl j) * Real.log (pi (.inl j)) +
        labyrinthEntropy (blockEE P) pi := by
  have hrate : markovEntropyRate pi P =
      -∑ a : I ⊕ E, pi a * ∑ b : I ⊕ E, P a b * Real.log (P a b) := by
    rw [markovEntropyRate_def]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ mul_assoc _ _ _
  rw [hrate, visibleEntropy_def, labyrinthEntropy_def, Fintype.sum_sum_type]
  have hE : ∑ d : E, pi (.inr d) * ∑ b : I ⊕ E, P (.inr d) b * Real.log (P (.inr d) b) =
      piMassE pi * ∑ j : I, pi (.inl j) * Real.log (pi (.inl j)) +
        ∑ d : E, pi (.inr d) * ∑ e : E, blockEE P d e * Real.log (blockEE P d e) := by
    simp_rw [Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib]
    congr 1
    have hinner : ∀ d : E,
        ∑ j : I, P (.inr d) (.inl j) * Real.log (P (.inr d) (.inl j)) =
          ∑ j : I, pi (.inl j) * Real.log (pi (.inl j)) := by
      intro d
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hH1 d j]
    simp_rw [hinner, ← Finset.sum_mul, piMassE_def]
  rw [hE]
  ring

/-- Relation between $H'(P_{\mathcal{E} \times \mathcal{E}})$ and the entropy rate $h(Z)$ of the
rescaled labyrinth chain $\widehat{P} = \pi(\mathcal{E})^{-1} P_{\mathcal{E} \times \mathcal{E}}$
with stationary distribution $\widehat{\pi}_{\mathcal{E}}$ (Section 3.2):
$H'(P_{\mathcal{E} \times \mathcal{E}}) = \pi(\mathcal{E})^2 h(Z) -
\pi(\mathcal{E})^2 \log \pi(\mathcal{E})$. -/
theorem labyrinthEntropy_eq_chainEntropy_rescaled [Fintype E] {P_EE : Matrix E E ℝ}
    {pi : I ⊕ E → ℝ} (hrow : ∀ d : E, ∑ e : E, P_EE d e = piMassE pi)
    (hE : 0 < piMassE pi) :
    labyrinthEntropy P_EE pi =
      (piMassE pi) ^ 2 * markovEntropyRate (piHatE pi) ((piMassE pi)⁻¹ • P_EE) -
        (piMassE pi) ^ 2 * Real.log (piMassE pi) := by
  have hE_ne : piMassE pi ≠ 0 := hE.ne'
  have hrate : markovEntropyRate (piHatE pi) ((piMassE pi)⁻¹ • P_EE) =
      -∑ d : E, piHatE pi d *
        ∑ e : E, ((piMassE pi)⁻¹ • P_EE) d e * Real.log (((piMassE pi)⁻¹ • P_EE) d e) := by
    rw [markovEntropyRate_def]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ mul_assoc _ _ _
  rw [labyrinthEntropy_def, hrate]
  have hsplit : ∑ d : E, pi (.inr d) * ∑ e : E, P_EE d e * Real.log (P_EE d e) =
      (piMassE pi) ^ 2 * Real.log (piMassE pi) +
        (piMassE pi) ^ 2 * ∑ d : E, piHatE pi d *
          ∑ e : E, ((piMassE pi)⁻¹ • P_EE) d e * Real.log (((piMassE pi)⁻¹ • P_EE) d e) := by
    have hlog : ∀ d e : E,
        P_EE d e * Real.log (P_EE d e) =
          P_EE d e * Real.log (piMassE pi) +
            piMassE pi * (((piMassE pi)⁻¹ * P_EE d e) *
              Real.log ((piMassE pi)⁻¹ * P_EE d e)) := by
      intro d e
      by_cases h0 : P_EE d e = 0
      · simp [h0]
      · have hprod : piMassE pi * ((piMassE pi)⁻¹ * P_EE d e) = P_EE d e :=
          mul_inv_cancel_left₀ hE_ne (P_EE d e)
        have hlog_eq : Real.log (P_EE d e) =
            Real.log (piMassE pi) + Real.log ((piMassE pi)⁻¹ * P_EE d e) := by
          rw [← Real.log_mul hE_ne (mul_ne_zero (inv_ne_zero hE_ne) h0), hprod]
        calc
          P_EE d e * Real.log (P_EE d e)
            = P_EE d e * Real.log (piMassE pi) +
                P_EE d e * Real.log ((piMassE pi)⁻¹ * P_EE d e) := by rw [hlog_eq]; ring
          _ = P_EE d e * Real.log (piMassE pi) +
                piMassE pi * (((piMassE pi)⁻¹ * P_EE d e) *
                  Real.log ((piMassE pi)⁻¹ * P_EE d e)) := by
                congr 1
                calc
                  P_EE d e * Real.log ((piMassE pi)⁻¹ * P_EE d e)
                    = (piMassE pi * ((piMassE pi)⁻¹ * P_EE d e)) *
                        Real.log ((piMassE pi)⁻¹ * P_EE d e) := by rw [hprod]
                  _ = piMassE pi * (((piMassE pi)⁻¹ * P_EE d e) *
                        Real.log ((piMassE pi)⁻¹ * P_EE d e)) := by ring
    have hterm : ∀ d : E,
        pi (.inr d) * ∑ e : E, P_EE d e * Real.log (P_EE d e) =
          pi (.inr d) * piMassE pi * Real.log (piMassE pi) +
            (piMassE pi) ^ 2 * (piHatE pi d * ∑ e : E, ((piMassE pi)⁻¹ • P_EE) d e *
              Real.log (((piMassE pi)⁻¹ • P_EE) d e)) := by
      intro d
      simp_rw [hlog d, Finset.sum_add_distrib, ← Finset.sum_mul, hrow d, piHatE_apply,
        Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      calc
        pi (.inr d) * (piMassE pi * Real.log (piMassE pi) +
            piMassE pi * ∑ e : E, ((piMassE pi)⁻¹ * P_EE d e) *
              Real.log ((piMassE pi)⁻¹ * P_EE d e))
          = pi (.inr d) * piMassE pi * Real.log (piMassE pi) +
              (piMassE pi * ((piMassE pi)⁻¹ * pi (.inr d))) * piMassE pi *
                ∑ e : E, ((piMassE pi)⁻¹ * P_EE d e) *
                  Real.log ((piMassE pi)⁻¹ * P_EE d e) := by
              rw [mul_inv_cancel_left₀ hE_ne]; ring
        _ = pi (.inr d) * piMassE pi * Real.log (piMassE pi) +
              (piMassE pi) ^ 2 * ((piMassE pi)⁻¹ * pi (.inr d) *
                ∑ e : E, ((piMassE pi)⁻¹ * P_EE d e) *
                  Real.log ((piMassE pi)⁻¹ * P_EE d e)) := by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← piMassE_def,
      ← Finset.mul_sum]
    ring
  rw [hsplit]
  ring

/-- Equivalence between maximizing total chain entropy $h(X)$ and maximizing the reduced
labyrinth entropy $H'(P_{\mathcal{E} \times \mathcal{E}})$ when `(H1)` holds and
$\pi_I$, $\pi_{\mathcal{E}}$, and $P_{I \times (I \sqcup \mathcal{E})}$ are fixed
(Section 2, lines 630–647). -/
theorem chainEntropy_le_iff_labyrinthEntropy_le [Fintype I] [Fintype E]
    {P₁ P₂ : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi₁ pi₂ : I ⊕ E → ℝ}
    (hH1₁ : SatisfiesH1 P₁ pi₁) (hH1₂ : SatisfiesH1 P₂ pi₂)
    (hpiI : ∀ i : I, pi₁ (.inl i) = pi₂ (.inl i))
    (hpiE : ∀ d : E, pi₁ (.inr d) = pi₂ (.inr d))
    (hPI : ∀ (i : I) (b : I ⊕ E), P₁ (.inl i) b = P₂ (.inl i) b) :
    markovEntropyRate pi₁ P₁ ≤ markovEntropyRate pi₂ P₂ ↔
      labyrinthEntropy (blockEE P₁) pi₁ ≤ labyrinthEntropy (blockEE P₂) pi₂ := by
  have hvis : visibleEntropy P₁ pi₁ = visibleEntropy P₂ pi₂ := by
    simp only [visibleEntropy_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hpiI i]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hPI i b]
  have hmass : piMassE pi₁ = piMassE pi₂ := by
    simp only [piMassE_def]
    exact Finset.sum_congr rfl fun d _ ↦ hpiE d
  have hemerg : (∑ j : I, pi₁ (.inl j) * Real.log (pi₁ (.inl j))) =
      ∑ j : I, pi₂ (.inl j) * Real.log (pi₂ (.inl j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hpiI j]
  rw [chainEntropy_eq_decomp hH1₁, chainEntropy_eq_decomp hH1₂, hvis, hmass, hemerg]
  constructor <;> intro h <;> linarith

/-- Equivalence between maximizing $h(X)$ and maximizing $H'(P_{\mathcal{E} \times \mathcal{E}})$
when `(H1)` and `(H2)` hold and $\pi_I$ ($\pi(I) \ne 0$) and $P_{I \times (I \sqcup \mathcal{E})}$
are fixed, deducing $\pi_{\mathcal{E}}$ automatically from Equation (4) (Section 2, lines
636–647). -/
theorem chainEntropy_le_iff_labyrinthEntropy_le_of_H2 [Fintype I] [Fintype E]
    {P₁ P₂ : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi₁ pi₂ : I ⊕ E → ℝ}
    (hstat₁ : IsStationaryMeasure P₁ pi₁) (hstat₂ : IsStationaryMeasure P₂ pi₂)
    (hpi₁ : IsProbDist pi₁) (hpi₂ : IsProbDist pi₂)
    (hH1₁ : SatisfiesH1 P₁ pi₁) (hH1₂ : SatisfiesH1 P₂ pi₂)
    (hH2₁ : SatisfiesH2 P₁ pi₁) (hH2₂ : SatisfiesH2 P₂ pi₂)
    (hI : piMassI pi₁ ≠ 0)
    (hpiI : ∀ i : I, pi₁ (.inl i) = pi₂ (.inl i))
    (hPI : ∀ (i : I) (b : I ⊕ E), P₁ (.inl i) b = P₂ (.inl i) b) :
    markovEntropyRate pi₁ P₁ ≤ markovEntropyRate pi₂ P₂ ↔
      labyrinthEntropy (blockEE P₁) pi₁ ≤ labyrinthEntropy (blockEE P₂) pi₂ := by
  have hmassI : piMassI pi₁ = piMassI pi₂ := by
    simp only [piMassI_def]
    exact Finset.sum_congr rfl fun i _ ↦ hpiI i
  have hpiE : ∀ d : E, pi₁ (.inr d) = pi₂ (.inr d) := by
    intro d
    rw [piE_eq_inv_piMassI_mul hstat₁ hpi₁ hH2₁ hI d,
      piE_eq_inv_piMassI_mul hstat₂ hpi₂ hH2₂ (hmassI ▸ hI) d, hmassI]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [blockIE_apply, hpiI i, hPI i (.inr d)]
  exact chainEntropy_le_iff_labyrinthEntropy_le hH1₁ hH1₂ hpiI hpiE hPI

/-- Concrete `Fin 1 ⊕ Fin 1` stationary Markov chain satisfying `(H1)` and `(H2)` showing that
the signs in the source display `obsres6.7.tex` line 742 (`-\pi(\mathcal{E})^2 h(Z) +
\pi(\mathcal{E})^2 \log \pi(\mathcal{E})`) are inverted: here $\pi(\mathcal{E}) = 1/2$ and
$h(Z) = 0$, so $H'(P_{\mathcal{E} \times \mathcal{E}}) = \frac{1}{4}\log 2 > 0$, whereas the
source expression equals $-\frac{1}{4}\log 2 < 0$. -/
theorem counterexample_rescaled_entropy_source_sign :
    let P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fun _ _ ↦ 1 / 2
    let pi : Fin 1 ⊕ Fin 1 → ℝ := fun _ ↦ 1 / 2
    IsStochasticMatrix P ∧
      IsPositiveDist pi ∧
      IsStationaryMeasure P pi ∧
      SatisfiesH1 P pi ∧
      SatisfiesH2 P pi ∧
      (∀ a b, 0 < P a b) ∧
      (∃ i : Fin 1, 0 < ∑ d : Fin 1, blockIE P i d) ∧
      0 < labyrinthEntropy (blockEE P) pi ∧
      -(piMassE pi) ^ 2 * markovEntropyRate (piHatE pi) (rescaledLabyrinthMatrix P pi) +
        (piMassE pi) ^ 2 * Real.log (piMassE pi) < 0 := by
  intro P pi
  have hP : IsStochasticMatrix P := by
    refine ⟨fun _ _ ↦ by norm_num [P], fun _ ↦ ?_⟩
    rw [Fintype.sum_sum_type]
    norm_num [P]
  have hpi : IsPositiveDist pi := by
    refine ⟨fun _ ↦ by norm_num [pi], ?_⟩
    rw [Fintype.sum_sum_type]
    norm_num [pi]
  have hstat : IsStationaryMeasure P pi := funext fun x ↦ by
    change ∑ a : Fin 1 ⊕ Fin 1, pi a * P a x = pi x
    rw [Fintype.sum_sum_type]
    norm_num [P, pi]
  have hH1 : SatisfiesH1 P pi := fun _ _ ↦ rfl
  have hH2 : SatisfiesH2 P pi := fun _ ↦ by
    simp only [piMassE_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    norm_num [P, pi]
  have hpos : ∀ a b, 0 < P a b := fun _ _ ↦ by norm_num [P]
  have hexit : ∃ i : Fin 1, 0 < ∑ d : Fin 1, blockIE P i d :=
    ⟨0, by simp only [blockIE_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
           norm_num [P]⟩
  have hmassE : piMassE pi = 1 / 2 := by
    rw [piMassE_def]
    norm_num [pi]
  have hhatP : rescaledLabyrinthMatrix P pi = fun _ _ ↦ 1 := by
    ext d e
    rw [rescaledLabyrinthMatrix_apply, hmassE]
    norm_num [P]
  have hhatPi : piHatE pi = fun _ ↦ 1 := by
    ext d
    rw [piHatE_apply, hmassE]
    norm_num [pi]
  have hz : markovEntropyRate (piHatE pi) (rescaledLabyrinthMatrix P pi) = 0 := by
    rw [markovEntropyRate_def, hhatP, hhatPi]
    simp only [Real.log_one, mul_zero, Finset.sum_const_zero, neg_zero]
  have hlog_neg : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlab : labyrinthEntropy (blockEE P) pi = -(1 / 4 : ℝ) * Real.log (1 / 2) := by
    rw [labyrinthEntropy_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, blockEE_apply]
    dsimp only [P, pi]
    ring
  refine ⟨hP, hpi, hstat, hH1, hH2, hpos, hexit, ?_, ?_⟩
  · rw [hlab]
    nlinarith
  · rw [hz, hmassE]
    nlinarith

end Entropy

section VisibleProcessNonPOMP

variable {I E : Type*}

/-- The visible process $\mathcal{O}_n$ from Remark 2.1: returns `some (X n)` when
$X_n \in I$ or $X_n \in \mathcal{E}$ with at least one neighbor $X_{n-1}, X_{n+1} \in I$, and
`none` (coding the hidden symbol $\mathfrak{e}$) when $X_{n-1}, X_n, X_{n+1} \in \mathcal{E}$. -/
@[expose] def visibleProcess (x : ℤ → I ⊕ E) (n : ℤ) : Option (I ⊕ E) :=
  match x n with
  | .inl i => some (.inl i)
  | .inr d =>
    match x (n - 1), x (n + 1) with
    | .inr _, .inr _ => none
    | _, _ => some (.inr d)

theorem visibleProcess_def (x : ℤ → I ⊕ E) (n : ℤ) :
    visibleProcess x n =
      match x n with
      | .inl i => some (.inl i)
      | .inr d =>
        match x (n - 1), x (n + 1) with
        | .inr _, .inr _ => none
        | _, _ => some (.inr d) := rfl

theorem visibleProcess_eq_none_iff (x : ℤ → I ⊕ E) (n : ℤ) :
    visibleProcess x n = none ↔
      (∃ d₁ : E, x (n - 1) = .inr d₁) ∧
        (∃ d₂ : E, x n = .inr d₂) ∧
        (∃ d₃ : E, x (n + 1) = .inr d₃) := by
  rw [visibleProcess_def]
  cases hx0 : x n with
  | inl i => simp
  | inr d₂ =>
    cases hx1 : x (n - 1) with
    | inl i₁ => simp
    | inr d₁ =>
      cases hx2 : x (n + 1) with
      | inl i₃ => simp
      | inr d₃ => simp

/-- If $X_{n-1} \in I$, then $\mathcal{O}_n \neq \mathfrak{e}$ (`none`), so
$\mathbb{P}(\mathcal{O}_n = \mathfrak{e} \mid X_k = a_k, k \le n) = 0$ whenever $a_{n-1} \in I$
(Remark 2.1). -/
theorem visibleProcess_ne_none_of_prev_inl {x : ℤ → I ⊕ E} {n : ℤ} {i : I}
    (hprev : x (n - 1) = .inl i) :
    visibleProcess x n ≠ none := by
  intro hnone
  obtain ⟨⟨d₁, hd₁⟩, _, _⟩ := (visibleProcess_eq_none_iff x n).mp hnone
  rw [hprev] at hd₁
  cases hd₁

/-- Under `(H2)` and constant labyrinth exit rate (Equation (3)), for every state
$d \in \mathcal{E}$ with $\pi(d) > 0$, the stationary probability of staying inside $\mathcal{E}$
at times $n-1, n, n+1$ given $X_n = d$ equals $\pi(\mathcal{E})^2 > 0$, contrasting with
`visibleProcess_ne_none_of_prev_inl` and showing that $(\mathcal{O}, X)$ is not a POMP/HMM
(Remark 2.1). -/
theorem stationary_three_step_labyrinth_prob [Fintype I] [Fintype E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ}
    (hP : IsStochasticMatrix P) (hpi : IsProbDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) (d : E) :
    ∑ c : E, ∑ e : E, pi (.inr c) * P (.inr c) (.inr d) * P (.inr d) (.inr e) =
      (piMassE pi) ^ 2 * pi (.inr d) := by
  have hrow := blockEE_rowSum_eq hP hpi hH1 d
  simp only [blockEE_apply] at hrow
  calc
    ∑ c : E, ∑ e : E, pi (.inr c) * P (.inr c) (.inr d) * P (.inr d) (.inr e)
      = (∑ c : E, pi (.inr c) * P (.inr c) (.inr d)) * ∑ e : E, P (.inr d) (.inr e) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ by rw [Finset.mul_sum]
    _ = (piMassE pi * pi (.inr d)) * piMassE pi := by rw [hH2 d, hrow]
    _ = (piMassE pi) ^ 2 * pi (.inr d) := by ring

end VisibleProcessNonPOMP

end Papers.arxiv_2402_14019
