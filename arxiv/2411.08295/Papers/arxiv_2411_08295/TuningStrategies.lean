module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Max Hird, Youjia Wang,
   "Improving the Convergence of Markov Chains via Permutations and Projections",
   arXiv:2411.08295v2, https://arxiv.org/abs/2411.08295v2, DOI: https://doi.org/10.1002/rsa.70016.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08295.AlternatingProjections
public import Papers.arxiv_2411_08295.MetropolisMH
public import Mathlib.Order.Filter.Extr

import PaperLib.Probability.MarkovChain.WeightedLp

/-!
# Tuning Strategies for Isometric Involution Samplers

Formalization of compiled Section 6 (`\section{Tuning strategies of $Q$}\label{sec:tuneQ}`,
`main_May2025_black.tex:1082-1148`) of Choi–Hird–Wang
(`arXiv:2411.08295`), proved strictly inside `namespace Papers.arxiv_2411_08295` under
standard Lean axioms:

* **Section 6.1 (Optimization and ELBO / Markov chain assignment)**:
  - Stationary projection membership $\Pi \in \mathcal{M}(\pi, Q)$ and Frobenius projection
    identification $\overline{P}(Q) = \overline{M}(Q)$ for $\pi$-reversible $P$ and
    $Q \in \mathcal{I}(\pi) \cap \mathcal{L}$.
  - Single-step KL and squared-Frobenius ELBO equivalences
    (`weightedKLDiv_permutedMixture_le_iff_rev`,
    `argmin_weightedKLDiv_permutedMixture_eq_argmax_isometricInvolution`,
    `argmin_weightedKLDiv_permutedMixture_eq_argmax_equiProbInvolution`,
    `weightedFrobeniusNormSq_permutedMixture_stationaryProj_pythagorean`,
    `weightedFrobeniusNormSq_permutedMixture_le_iff_rev`, and the corresponding `argmin`/`argmax`
    set equalities over $\mathcal{I}(\pi) \cap \mathcal{L}$ and $\Psi(\pi)$).
  - Multidimensional $l$-step alternating-projection KL and squared-Frobenius ELBO equivalences
    (`weightedKLDiv_altProjSeq_le_iff_sum_rev`,
    `argmin_weightedKLDiv_altProjSeq_eq_argmax_sum`,
    `weightedFrobeniusNormSq_altProjSeq_le_iff_sum_rev`,
    `argmin_weightedFrobeniusNormSq_altProjSeq_eq_argmax_sum`).
* **Section 6.2 (Adaptive equi-energy swap)**:
  - `adaptiveSwapPerm` and `isEquiProbInvolution_adaptiveSwapPerm`, preserving $\Psi(\pi_\beta)$
    when swapping an unmapped equi-energy pair $H(x) = H(y)$.
* **Section 6.4 (Symmetrizing the target distribution)**:
  - `symmetrizedHamiltonian`, `symmetrizedGibbsDist`, symmetry under negation, full-support
    probability property, and `Equiv.neg S` membership in $\Psi(\mu_\beta)$.
-/

public section

namespace Papers.arxiv_2411_08295

open scoped BigOperators Matrix ENNReal
open Finset Filter Matrix ProbabilityTheory PaperLib.ProbabilityTheory

section OptimizationAndELBO

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Any $Q \in \mathcal{I}(\pi) \cap \mathcal{L}$ is $\pi$-reversible and hence
$\pi$-stationary (Section 6.1). -/
theorem isReversibleMeasure_and_stationaryMeasure_of_isIsometricInvolution
    {π : S → ℝ} {Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q) :
    IsReversibleMeasure Q π ∧ IsStationaryMeasure Q π := by
  have hrev := isReversibleMeasure_of_isIsometricInvolution hπ hQ
  exact ⟨hrev, hrev.isStationaryMeasure hQst⟩

/-- For $Q \in \mathcal{I}(\pi) \cap \mathcal{L}$ and $\pi \in \mathcal{P}(S)$, $Q$ is
$\pi$-reversible, hence $\pi$-stationary, and the stationary matrix $\Pi$ belongs to the Frobenius
subspace $\mathcal{M}(\pi, Q)$. -/
theorem stationaryProj_mem_frobSubspace {π : S → ℝ} {Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q) :
    stationaryProj π ∈ frobSubspace Q := by
  rw [mem_frobSubspace_iff]
  exact (conj_stationaryProj_eq hπ hQ hQst).symm

omit [DecidableEq S] in
/-- For $\pi$-reversible $P \in \mathcal{L}(\pi)$ and $Q \in \mathcal{I}(\pi) \cap \mathcal{L}$,
the permuted mixture $\overline{P}(Q) = \frac{1}{2}(P + Q P^* Q)$ coincides with the Frobenius
orthogonal projection $\overline{M}(Q) = \frac{1}{2}(P + Q P Q)$. -/
theorem permutedMixture_eq_frobProj {π : S → ℝ} {Q P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hrev : IsReversibleMeasure P π) :
    permutedMixture π Q P = frobProj Q P := by
  rw [← piQMix_half_eq_permutedMixture hπ.pos hrev, piQMix_def, frobProj_def, smul_add]
  norm_num

/-- Pairwise single-step KL ELBO equivalence (Section 6.1): for $P \in \mathcal{S}(\pi)$ and
$Q_1, Q_2 \in \mathcal{I}(\pi) \cap \mathcal{L}$,
$D^\pi_{KL}(\overline{P}(Q_1) \| \Pi) \le D^\pi_{KL}(\overline{P}(Q_2) \| \Pi) \iff
D^\pi_{KL}(P \| \overline{P}(Q_2)) \le D^\pi_{KL}(P \| \overline{P}(Q_1))$. -/
theorem weightedKLDiv_permutedMixture_le_iff_rev {π : S → ℝ} {P Q₁ Q₂ : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    (hQ₁ : IsIsometricInvolution π Q₁) (hQ₁st : IsStochasticMatrix Q₁)
    (hQ₂ : IsIsometricInvolution π Q₂) (hQ₂st : IsStochasticMatrix Q₂) :
    weightedKLDiv π (permutedMixture π Q₁ P) (stationaryProj π) ≤
      weightedKLDiv π (permutedMixture π Q₂ P) (stationaryProj π) ↔
    weightedKLDiv π P (permutedMixture π Q₂ P) ≤
      weightedKLDiv π P (permutedMixture π Q₁ P) := by
  set a₁ := weightedKLDiv π P (permutedMixture π Q₁ P)
  set b₁ := weightedKLDiv π (permutedMixture π Q₁ P) (stationaryProj π)
  set a₂ := weightedKLDiv π P (permutedMixture π Q₂ P)
  set b₂ := weightedKLDiv π (permutedMixture π Q₂ P) (stationaryProj π)
  set c := weightedKLDiv π P (stationaryProj π)
  have h1 : a₁ + b₁ = c :=
    (weightedKLDiv_permutedMixture_stationaryProj_pythagorean hπ hP hPstat hQ₁ hQ₁st).2.1
  have h2 : a₂ + b₂ = c :=
    (weightedKLDiv_permutedMixture_stationaryProj_pythagorean hπ hP hPstat hQ₂ hQ₂st).2.1
  have hc : c ≠ ⊤ := weightedKLDiv_stationaryProj_ne_top hπ hP
  have ha₁ : a₁ ≠ ⊤ := ne_top_of_le_ne_top hc (le_self_add.trans_eq h1)
  have hb₁ : b₁ ≠ ⊤ := ne_top_of_le_ne_top hc (le_add_self.trans_eq h1)
  have ha₂ : a₂ ≠ ⊤ := ne_top_of_le_ne_top hc (le_self_add.trans_eq h2)
  have hb₂ : b₂ ≠ ⊤ := ne_top_of_le_ne_top hc (le_add_self.trans_eq h2)
  have hr1 : a₁.toReal + b₁.toReal = c.toReal := by rw [← ENNReal.toReal_add ha₁ hb₁, h1]
  have hr2 : a₂.toReal + b₂.toReal = c.toReal := by rw [← ENNReal.toReal_add ha₂ hb₂, h2]
  rw [← ENNReal.toReal_le_toReal hb₁ hb₂, ← ENNReal.toReal_le_toReal ha₂ ha₁]
  constructor <;> intro h <;> linarith

/-- Single-step KL ELBO set equality over isometric involution transition matrices
$Q \in \mathcal{I}(\pi) \cap \mathcal{L}$ (Section 6.1, Equations (1094) & (1099)):
$\arg\min_{Q \in \mathcal{I}(\pi) \cap \mathcal{L}} D^\pi_{KL}(\overline{P}(Q) \| \Pi) =
\arg\max_{Q \in \mathcal{I}(\pi) \cap \mathcal{L}} D^\pi_{KL}(P \| \overline{P}(Q))$. -/
theorem argmin_weightedKLDiv_permutedMixture_eq_argmax_isometricInvolution
    {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π) :
    {Q : Matrix S S ℝ |
      IsIsometricInvolution π Q ∧ IsStochasticMatrix Q ∧
      IsMinOn (fun M : Matrix S S ℝ ↦
        weightedKLDiv π (permutedMixture π M P) (stationaryProj π))
        {M : Matrix S S ℝ | IsIsometricInvolution π M ∧ IsStochasticMatrix M} Q} =
    {Q : Matrix S S ℝ |
      IsIsometricInvolution π Q ∧ IsStochasticMatrix Q ∧
      IsMaxOn (fun M : Matrix S S ℝ ↦
        weightedKLDiv π P (permutedMixture π M P))
        {M : Matrix S S ℝ | IsIsometricInvolution π M ∧ IsStochasticMatrix M} Q} := by
  ext Q
  simp only [Set.mem_ofPred_eq, isMinOn_iff, isMaxOn_iff]
  refine and_congr_right fun hQ ↦ and_congr_right fun hQst ↦ forall_congr' fun M ↦
    imp_congr_right fun (hMmem : IsIsometricInvolution π M ∧ IsStochasticMatrix M) ↦
      weightedKLDiv_permutedMixture_le_iff_rev hπ hP hPstat hQ hQst hMmem.1 hMmem.2

/-- Single-step KL ELBO set equality over equi-probability involutions $\psi \in \Psi(\pi)$
(Section 6.1, Equations (1094) & (1099)):
$\arg\min_{\psi \in \Psi(\pi)} D^\pi_{KL}(\overline{P}(Q_\psi) \| \Pi) =
\arg\max_{\psi \in \Psi(\pi)} D^\pi_{KL}(P \| \overline{P}(Q_\psi))$. -/
theorem argmin_weightedKLDiv_permutedMixture_eq_argmax_equiProbInvolution
    {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π) :
    {ψ : Equiv.Perm S |
      IsEquiProbInvolution π ψ ∧
      IsMinOn (fun σ : Equiv.Perm S ↦
        weightedKLDiv π (permutedMixture π (σ.permMatrix ℝ) P) (stationaryProj π))
        {σ : Equiv.Perm S | IsEquiProbInvolution π σ} ψ} =
    {ψ : Equiv.Perm S |
      IsEquiProbInvolution π ψ ∧
      IsMaxOn (fun σ : Equiv.Perm S ↦
        weightedKLDiv π P (permutedMixture π (σ.permMatrix ℝ) P))
        {σ : Equiv.Perm S | IsEquiProbInvolution π σ} ψ} := by
  ext ψ
  simp only [Set.mem_ofPred_eq, isMinOn_iff, isMaxOn_iff]
  refine and_congr_right fun hψ ↦ forall_congr' fun σ ↦ imp_congr_right fun hσ ↦ ?_
  obtain ⟨hQψ, hQψst⟩ := (isIsometricInvolution_and_stochastic_iff_permMatrix hπ _).mpr ⟨ψ, hψ, rfl⟩
  obtain ⟨hQσ, hQσst⟩ := (isIsometricInvolution_and_stochastic_iff_permMatrix hπ _).mpr ⟨σ, hσ, rfl⟩
  exact weightedKLDiv_permutedMixture_le_iff_rev hπ hP hPstat hQψ hQψst hQσ hQσst

/-- Single-step squared-Frobenius Pythagorean identity at $\Pi$ (Section 6.1): for $\pi$-reversible
$P \in \mathcal{L}(\pi)$ and $Q \in \mathcal{I}(\pi) \cap \mathcal{L}$,
$\|P - \Pi\|_F^2 = \|P - \overline{P}(Q)\|_F^2 + \|\overline{P}(Q) - \Pi\|_F^2$. -/
theorem weightedFrobeniusNormSq_permutedMixture_stationaryProj_pythagorean
    {π : S → ℝ} {Q P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hrev : IsReversibleMeasure P π)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q) :
    weightedFrobeniusNormSq π (P - stationaryProj π) =
      weightedFrobeniusNormSq π (P - permutedMixture π Q P) +
      weightedFrobeniusNormSq π (permutedMixture π Q P - stationaryProj π) := by
  rw [permutedMixture_eq_frobProj hπ hrev]
  exact frobProj_pythagorean hπ hQ P (stationaryProj_mem_frobSubspace hπ hQ hQst)

/-- Pairwise single-step squared-Frobenius ELBO equivalence (Section 6.1): for $\pi$-reversible
$P \in \mathcal{L}(\pi)$ and $Q_1, Q_2 \in \mathcal{I}(\pi) \cap \mathcal{L}$,
$\|\overline{P}(Q_1) - \Pi\|_F^2 \le \|\overline{P}(Q_2) - \Pi\|_F^2 \iff
\|P - \overline{P}(Q_2)\|_F^2 \le \|P - \overline{P}(Q_1)\|_F^2$. -/
theorem weightedFrobeniusNormSq_permutedMixture_le_iff_rev
    {π : S → ℝ} {P Q₁ Q₂ : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hrev : IsReversibleMeasure P π)
    (hQ₁ : IsIsometricInvolution π Q₁) (hQ₁st : IsStochasticMatrix Q₁)
    (hQ₂ : IsIsometricInvolution π Q₂) (hQ₂st : IsStochasticMatrix Q₂) :
    weightedFrobeniusNormSq π (permutedMixture π Q₁ P - stationaryProj π) ≤
      weightedFrobeniusNormSq π (permutedMixture π Q₂ P - stationaryProj π) ↔
    weightedFrobeniusNormSq π (P - permutedMixture π Q₂ P) ≤
      weightedFrobeniusNormSq π (P - permutedMixture π Q₁ P) := by
  have h1 := weightedFrobeniusNormSq_permutedMixture_stationaryProj_pythagorean hπ hrev hQ₁ hQ₁st
  have h2 := weightedFrobeniusNormSq_permutedMixture_stationaryProj_pythagorean hπ hrev hQ₂ hQ₂st
  constructor <;> intro h <;> linarith

/-- Single-step squared-Frobenius ELBO set equality over isometric involution transition matrices
$Q \in \mathcal{I}(\pi) \cap \mathcal{L}$ (Section 6.1, Equations (1095) & (1100)):
$\arg\min_{Q \in \mathcal{I}(\pi) \cap \mathcal{L}} \|\overline{P}(Q) - \Pi\|_F^2 =
\arg\max_{Q \in \mathcal{I}(\pi) \cap \mathcal{L}} \|P - \overline{P}(Q)\|_F^2$. -/
theorem argmin_weightedFrobeniusNormSq_permutedMixture_eq_argmax_isometricInvolution
    {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hrev : IsReversibleMeasure P π) :
    {Q : Matrix S S ℝ |
      IsIsometricInvolution π Q ∧ IsStochasticMatrix Q ∧
      IsMinOn (fun M : Matrix S S ℝ ↦
        weightedFrobeniusNormSq π (permutedMixture π M P - stationaryProj π))
        {M : Matrix S S ℝ | IsIsometricInvolution π M ∧ IsStochasticMatrix M} Q} =
    {Q : Matrix S S ℝ |
      IsIsometricInvolution π Q ∧ IsStochasticMatrix Q ∧
      IsMaxOn (fun M : Matrix S S ℝ ↦
        weightedFrobeniusNormSq π (P - permutedMixture π M P))
        {M : Matrix S S ℝ | IsIsometricInvolution π M ∧ IsStochasticMatrix M} Q} := by
  ext Q
  simp only [Set.mem_ofPred_eq, isMinOn_iff, isMaxOn_iff]
  refine and_congr_right fun hQ ↦ and_congr_right fun hQst ↦ forall_congr' fun M ↦
    imp_congr_right fun (hMmem : IsIsometricInvolution π M ∧ IsStochasticMatrix M) ↦
      weightedFrobeniusNormSq_permutedMixture_le_iff_rev hπ hrev hQ hQst hMmem.1 hMmem.2

/-- Single-step squared-Frobenius ELBO set equality over equi-probability involutions
$\psi \in \Psi(\pi)$ (Section 6.1, Equations (1095) & (1100)):
$\arg\min_{\psi \in \Psi(\pi)} \|\overline{P}(Q_\psi) - \Pi\|_F^2 =
\arg\max_{\psi \in \Psi(\pi)} \|P - \overline{P}(Q_\psi)\|_F^2$. -/
theorem argmin_weightedFrobeniusNormSq_permutedMixture_eq_argmax_equiProbInvolution
    {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hrev : IsReversibleMeasure P π) :
    {ψ : Equiv.Perm S |
      IsEquiProbInvolution π ψ ∧
      IsMinOn (fun σ : Equiv.Perm S ↦
        weightedFrobeniusNormSq π (permutedMixture π (σ.permMatrix ℝ) P - stationaryProj π))
        {σ : Equiv.Perm S | IsEquiProbInvolution π σ} ψ} =
    {ψ : Equiv.Perm S |
      IsEquiProbInvolution π ψ ∧
      IsMaxOn (fun σ : Equiv.Perm S ↦
        weightedFrobeniusNormSq π (P - permutedMixture π (σ.permMatrix ℝ) P))
        {σ : Equiv.Perm S | IsEquiProbInvolution π σ} ψ} := by
  ext ψ
  simp only [Set.mem_ofPred_eq, isMinOn_iff, isMaxOn_iff]
  refine and_congr_right fun hψ ↦ forall_congr' fun σ ↦ imp_congr_right fun hσ ↦ ?_
  obtain ⟨hQψ, hQψst⟩ := (isIsometricInvolution_and_stochastic_iff_permMatrix hπ _).mpr ⟨ψ, hψ, rfl⟩
  obtain ⟨hQσ, hQσst⟩ := (isIsometricInvolution_and_stochastic_iff_permMatrix hπ _).mpr ⟨σ, hσ, rfl⟩
  exact weightedFrobeniusNormSq_permutedMixture_le_iff_rev hπ hrev hQψ hQψst hQσ hQσst

private lemma altProjSeq_kl_sum_add_eq {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) (l : ℕ) :
    (∑ j ∈ Finset.range l,
        weightedKLDiv π (altProjSeq π hm Qs P j) (altProjSeq π hm Qs P (j + 1))) +
      weightedKLDiv π (altProjSeq π hm Qs P l) (stationaryProj π) =
      weightedKLDiv π P (stationaryProj π) := by
  have hdecomp := weightedKLDiv_altProjSeq_decomp hm hπ hP hPstat hQ hQst
    (stationaryProj_mem_commonPiQSelfAdjoint hπ hQ hQst) (Nat.zero_le l)
  simpa [altProjSeq_zero, Nat.Ico_zero_eq_range] using hdecomp.symm

/-- Pairwise multidimensional $l$-step KL ELBO equivalence (Section 6.1, Equations (1106)–(1107)):
for $m > 0$, $l \in \mathbb{N}$, $P \in \mathcal{S}(\pi)$, and two tuples of equi-probability
involutions $\psi^{(1)}, \psi^{(2)} \in \Psi(\pi)^m$,
$D^\pi_{KL}(R_l(Q_{\psi^{(1)}_0}, \ldots, Q_{\psi^{(1)}_{m-1}}, P) \| \Pi) \le
D^\pi_{KL}(R_l(Q_{\psi^{(2)}_0}, \ldots, Q_{\psi^{(2)}_{m-1}}, P) \| \Pi)$ if and only if
$\sum_{j=0}^{l-1} D^\pi_{KL}(R_j^{(2)} \| R_{j+1}^{(2)}) \le
\sum_{j=0}^{l-1} D^\pi_{KL}(R_j^{(1)} \| R_{j+1}^{(1)})$. -/
theorem weightedKLDiv_altProjSeq_le_iff_sum_rev
    {π : S → ℝ} {m : ℕ} (hm : 0 < m) {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    {ψ₁ ψ₂ : Fin m → Equiv.Perm S}
    (hψ₁ : ∀ i : Fin m, IsEquiProbInvolution π (ψ₁ i))
    (hψ₂ : ∀ i : Fin m, IsEquiProbInvolution π (ψ₂ i)) (l : ℕ) :
    weightedKLDiv π (altProjSeq π hm (fun i ↦ (ψ₁ i).permMatrix ℝ) P l) (stationaryProj π) ≤
      weightedKLDiv π (altProjSeq π hm (fun i ↦ (ψ₂ i).permMatrix ℝ) P l) (stationaryProj π) ↔
    (∑ j ∈ Finset.range l,
      weightedKLDiv π
        (altProjSeq π hm (fun i ↦ (ψ₂ i).permMatrix ℝ) P j)
        (altProjSeq π hm (fun i ↦ (ψ₂ i).permMatrix ℝ) P (j + 1))) ≤
    (∑ j ∈ Finset.range l,
      weightedKLDiv π
        (altProjSeq π hm (fun i ↦ (ψ₁ i).permMatrix ℝ) P j)
        (altProjSeq π hm (fun i ↦ (ψ₁ i).permMatrix ℝ) P (j + 1))) := by
  set Qs₁ : Fin m → Matrix S S ℝ := fun i ↦ (ψ₁ i).permMatrix ℝ
  set Qs₂ : Fin m → Matrix S S ℝ := fun i ↦ (ψ₂ i).permMatrix ℝ
  have hQ₁ : ∀ k : Fin m, IsIsometricInvolution π (Qs₁ k) := fun k ↦
    ((isIsometricInvolution_and_stochastic_iff_permMatrix hπ _).mpr ⟨ψ₁ k, hψ₁ k, rfl⟩).1
  have hQ₁st : ∀ k : Fin m, IsStochasticMatrix (Qs₁ k) := fun k ↦
    isStochasticMatrix_permMatrix (ψ₁ k)
  have hQ₂ : ∀ k : Fin m, IsIsometricInvolution π (Qs₂ k) := fun k ↦
    ((isIsometricInvolution_and_stochastic_iff_permMatrix hπ _).mpr ⟨ψ₂ k, hψ₂ k, rfl⟩).1
  have hQ₂st : ∀ k : Fin m, IsStochasticMatrix (Qs₂ k) := fun k ↦
    isStochasticMatrix_permMatrix (ψ₂ k)
  set a₁ := ∑ j ∈ Finset.range l,
    weightedKLDiv π (altProjSeq π hm Qs₁ P j) (altProjSeq π hm Qs₁ P (j + 1))
  set b₁ := weightedKLDiv π (altProjSeq π hm Qs₁ P l) (stationaryProj π)
  set a₂ := ∑ j ∈ Finset.range l,
    weightedKLDiv π (altProjSeq π hm Qs₂ P j) (altProjSeq π hm Qs₂ P (j + 1))
  set b₂ := weightedKLDiv π (altProjSeq π hm Qs₂ P l) (stationaryProj π)
  set c := weightedKLDiv π P (stationaryProj π)
  have h1 : a₁ + b₁ = c := altProjSeq_kl_sum_add_eq hm hπ hP hPstat hQ₁ hQ₁st l
  have h2 : a₂ + b₂ = c := altProjSeq_kl_sum_add_eq hm hπ hP hPstat hQ₂ hQ₂st l
  have hc : c ≠ ⊤ := weightedKLDiv_stationaryProj_ne_top hπ hP
  have ha₁ : a₁ ≠ ⊤ := ne_top_of_le_ne_top hc (le_self_add.trans_eq h1)
  have hb₁ : b₁ ≠ ⊤ := ne_top_of_le_ne_top hc (le_add_self.trans_eq h1)
  have ha₂ : a₂ ≠ ⊤ := ne_top_of_le_ne_top hc (le_self_add.trans_eq h2)
  have hb₂ : b₂ ≠ ⊤ := ne_top_of_le_ne_top hc (le_add_self.trans_eq h2)
  have hr1 : a₁.toReal + b₁.toReal = c.toReal := by rw [← ENNReal.toReal_add ha₁ hb₁, h1]
  have hr2 : a₂.toReal + b₂.toReal = c.toReal := by rw [← ENNReal.toReal_add ha₂ hb₂, h2]
  rw [← ENNReal.toReal_le_toReal hb₁ hb₂, ← ENNReal.toReal_le_toReal ha₂ ha₁]
  constructor <;> intro h <;> linarith

/-- Multidimensional $l$-step KL ELBO set equality over $\Psi(\pi)^m$ (Section 6.1,
Equations (1106)–(1107)):
$\arg\min_{\psi \in \Psi(\pi)^m}
D^\pi_{KL}(R_l(Q_{\psi_0}, \ldots, Q_{\psi_{m-1}}, P) \| \Pi) =
\arg\max_{\psi \in \Psi(\pi)^m}
\sum_{j=0}^{l-1} D^\pi_{KL}(R_j(Q_{\psi_0}, \ldots, Q_{\psi_{m-1}}, P) \|
R_{j+1}(Q_{\psi_0}, \ldots, Q_{\psi_{m-1}}, P))$. -/
theorem argmin_weightedKLDiv_altProjSeq_eq_argmax_sum
    {π : S → ℝ} {m : ℕ} (hm : 0 < m) {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    (l : ℕ) :
    {ψ : Fin m → Equiv.Perm S |
      (∀ i : Fin m, IsEquiProbInvolution π (ψ i)) ∧
      IsMinOn (fun σ : Fin m → Equiv.Perm S ↦
        weightedKLDiv π (altProjSeq π hm (fun i ↦ (σ i).permMatrix ℝ) P l) (stationaryProj π))
        {σ : Fin m → Equiv.Perm S | ∀ i : Fin m, IsEquiProbInvolution π (σ i)} ψ} =
    {ψ : Fin m → Equiv.Perm S |
      (∀ i : Fin m, IsEquiProbInvolution π (ψ i)) ∧
      IsMaxOn (fun σ : Fin m → Equiv.Perm S ↦
        ∑ j ∈ Finset.range l,
          weightedKLDiv π
            (altProjSeq π hm (fun i ↦ (σ i).permMatrix ℝ) P j)
            (altProjSeq π hm (fun i ↦ (σ i).permMatrix ℝ) P (j + 1)))
        {σ : Fin m → Equiv.Perm S | ∀ i : Fin m, IsEquiProbInvolution π (σ i)} ψ} := by
  ext ψ
  simp only [Set.mem_ofPred_eq, isMinOn_iff, isMaxOn_iff]
  refine and_congr_right fun hψ ↦ forall_congr' fun σ ↦ imp_congr_right fun hσ ↦ ?_
  exact weightedKLDiv_altProjSeq_le_iff_sum_rev hm hπ hP hPstat hψ hσ l

private lemma altProjSeq_frob_sum_add_eq {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) (l : ℕ) :
    (∑ j ∈ Finset.range l,
        weightedFrobeniusNormSq π (altProjSeq π hm Qs P j - altProjSeq π hm Qs P (j + 1))) +
      weightedFrobeniusNormSq π (altProjSeq π hm Qs P l - stationaryProj π) =
      weightedFrobeniusNormSq π (P - stationaryProj π) := by
  have hdecomp := weightedFrobeniusNormSq_altProjSeq_decomp hm hπ hrev hQ
    (stationaryProj_mem_commonPiQSelfAdjoint hπ hQ hQst) (Nat.zero_le l)
  simpa [altProjSeq_zero, Nat.Ico_zero_eq_range] using hdecomp.symm

/-- Pairwise multidimensional $l$-step squared-Frobenius ELBO equivalence (Section 6.1,
Equations (1108)–(1109)): for $m > 0$, $l \in \mathbb{N}$, $\pi$-reversible $P \in
\mathcal{L}(\pi)$,
and two tuples $\psi^{(1)}, \psi^{(2)} \in \Psi(\pi)^m$,
$\|R_l(Q_{\psi^{(1)}_0}, \ldots, Q_{\psi^{(1)}_{m-1}}, P) - \Pi\|_F^2 \le
\|R_l(Q_{\psi^{(2)}_0}, \ldots, Q_{\psi^{(2)}_{m-1}}, P) - \Pi\|_F^2$ if and only if
$\sum_{j=0}^{l-1} \|R_j^{(2)} - R_{j+1}^{(2)}\|_F^2 \le
\sum_{j=0}^{l-1} \|R_j^{(1)} - R_{j+1}^{(1)}\|_F^2$. -/
theorem weightedFrobeniusNormSq_altProjSeq_le_iff_sum_rev
    {π : S → ℝ} {m : ℕ} (hm : 0 < m) {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hrev : IsReversibleMeasure P π)
    {ψ₁ ψ₂ : Fin m → Equiv.Perm S}
    (hψ₁ : ∀ i : Fin m, IsEquiProbInvolution π (ψ₁ i))
    (hψ₂ : ∀ i : Fin m, IsEquiProbInvolution π (ψ₂ i)) (l : ℕ) :
    weightedFrobeniusNormSq π
        (altProjSeq π hm (fun i ↦ (ψ₁ i).permMatrix ℝ) P l - stationaryProj π) ≤
      weightedFrobeniusNormSq π
        (altProjSeq π hm (fun i ↦ (ψ₂ i).permMatrix ℝ) P l - stationaryProj π) ↔
    (∑ j ∈ Finset.range l,
      weightedFrobeniusNormSq π
        (altProjSeq π hm (fun i ↦ (ψ₂ i).permMatrix ℝ) P j -
          altProjSeq π hm (fun i ↦ (ψ₂ i).permMatrix ℝ) P (j + 1))) ≤
    (∑ j ∈ Finset.range l,
      weightedFrobeniusNormSq π
        (altProjSeq π hm (fun i ↦ (ψ₁ i).permMatrix ℝ) P j -
          altProjSeq π hm (fun i ↦ (ψ₁ i).permMatrix ℝ) P (j + 1))) := by
  set Qs₁ : Fin m → Matrix S S ℝ := fun i ↦ (ψ₁ i).permMatrix ℝ
  set Qs₂ : Fin m → Matrix S S ℝ := fun i ↦ (ψ₂ i).permMatrix ℝ
  have hQ₁ : ∀ k : Fin m, IsIsometricInvolution π (Qs₁ k) := fun k ↦
    ((isIsometricInvolution_and_stochastic_iff_permMatrix hπ _).mpr ⟨ψ₁ k, hψ₁ k, rfl⟩).1
  have hQ₁st : ∀ k : Fin m, IsStochasticMatrix (Qs₁ k) := fun k ↦
    isStochasticMatrix_permMatrix (ψ₁ k)
  have hQ₂ : ∀ k : Fin m, IsIsometricInvolution π (Qs₂ k) := fun k ↦
    ((isIsometricInvolution_and_stochastic_iff_permMatrix hπ _).mpr ⟨ψ₂ k, hψ₂ k, rfl⟩).1
  have hQ₂st : ∀ k : Fin m, IsStochasticMatrix (Qs₂ k) := fun k ↦
    isStochasticMatrix_permMatrix (ψ₂ k)
  have h1 := altProjSeq_frob_sum_add_eq hm hπ hrev hQ₁ hQ₁st l
  have h2 := altProjSeq_frob_sum_add_eq hm hπ hrev hQ₂ hQ₂st l
  constructor <;> intro h <;> linarith

/-- Multidimensional $l$-step squared-Frobenius ELBO set equality over $\Psi(\pi)^m$ (Section 6.1,
Equations (1108)–(1109)):
$\arg\min_{\psi \in \Psi(\pi)^m}
\|R_l(Q_{\psi_0}, \ldots, Q_{\psi_{m-1}}, P) - \Pi\|_F^2 =
\arg\max_{\psi \in \Psi(\pi)^m}
\sum_{j=0}^{l-1} \|R_j(Q_{\psi_0}, \ldots, Q_{\psi_{m-1}}, P) -
R_{j+1}(Q_{\psi_0}, \ldots, Q_{\psi_{m-1}}, P)\|_F^2$. -/
theorem argmin_weightedFrobeniusNormSq_altProjSeq_eq_argmax_sum
    {π : S → ℝ} {m : ℕ} (hm : 0 < m) {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hrev : IsReversibleMeasure P π) (l : ℕ) :
    {ψ : Fin m → Equiv.Perm S |
      (∀ i : Fin m, IsEquiProbInvolution π (ψ i)) ∧
      IsMinOn (fun σ : Fin m → Equiv.Perm S ↦
        weightedFrobeniusNormSq π
          (altProjSeq π hm (fun i ↦ (σ i).permMatrix ℝ) P l - stationaryProj π))
        {σ : Fin m → Equiv.Perm S | ∀ i : Fin m, IsEquiProbInvolution π (σ i)} ψ} =
    {ψ : Fin m → Equiv.Perm S |
      (∀ i : Fin m, IsEquiProbInvolution π (ψ i)) ∧
      IsMaxOn (fun σ : Fin m → Equiv.Perm S ↦
        ∑ j ∈ Finset.range l,
          weightedFrobeniusNormSq π
            (altProjSeq π hm (fun i ↦ (σ i).permMatrix ℝ) P j -
              altProjSeq π hm (fun i ↦ (σ i).permMatrix ℝ) P (j + 1)))
        {σ : Fin m → Equiv.Perm S | ∀ i : Fin m, IsEquiProbInvolution π (σ i)} ψ} := by
  ext ψ
  simp only [Set.mem_ofPred_eq, isMinOn_iff, isMaxOn_iff]
  refine and_congr_right fun hψ ↦ forall_congr' fun σ ↦ imp_congr_right fun hσ ↦ ?_
  exact weightedFrobeniusNormSq_altProjSeq_le_iff_sum_rev hm hπ hrev hψ hσ l

end OptimizationAndELBO

section AdaptiveEquiEnergySwap

/-- Adaptive equi-energy swap update (Section 6.2, `subsec:tuneQsingle`, lines 1125–1130):
given a current permutation $\psi$ and states $x, y$, if $x$ and $y$ are both fixed points of
$\psi$ ($\psi(x) = x$ and $\psi(y) = y$), update $\psi$ by swapping $x$ and $y$ (so
$\psi'(x) = y$, $\psi'(y) = x$, and $\psi'(z) = \psi(z)$ for all $z \notin \{x, y\}$); otherwise
leave $\psi$ unchanged. -/
def adaptiveSwapPerm {S : Type*} [DecidableEq S] (ψ : Equiv.Perm S) (x y : S) : Equiv.Perm S :=
  if ψ x = x ∧ ψ y = y then ψ * Equiv.swap x y else ψ

lemma adaptiveSwapPerm_def {S : Type*} [DecidableEq S] (ψ : Equiv.Perm S) (x y : S) :
    adaptiveSwapPerm ψ x y = if ψ x = x ∧ ψ y = y then ψ * Equiv.swap x y else ψ := by
  rfl

@[simp]
lemma adaptiveSwapPerm_apply {S : Type*} [DecidableEq S] (ψ : Equiv.Perm S) (x y z : S) :
    adaptiveSwapPerm ψ x y z =
      if ψ x = x ∧ ψ y = y then ψ (Equiv.swap x y z) else ψ z := by
  rw [adaptiveSwapPerm_def]
  split_ifs <;> rfl

lemma adaptiveSwapPerm_apply_left {S : Type*} [DecidableEq S] {ψ : Equiv.Perm S} {x y : S}
    (hx : ψ x = x) (hy : ψ y = y) :
    adaptiveSwapPerm ψ x y x = y := by
  simp [hx, hy]

lemma adaptiveSwapPerm_apply_right {S : Type*} [DecidableEq S] {ψ : Equiv.Perm S} {x y : S}
    (hx : ψ x = x) (hy : ψ y = y) :
    adaptiveSwapPerm ψ x y y = x := by
  simp [hx, hy]

lemma adaptiveSwapPerm_apply_of_ne {S : Type*} [DecidableEq S] {ψ : Equiv.Perm S} {x y z : S}
    (hzx : z ≠ x) (hzy : z ≠ y) :
    adaptiveSwapPerm ψ x y z = ψ z := by
  rw [adaptiveSwapPerm_apply]
  split_ifs
  · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
  · rfl

/-- Invariance of $\Psi(\pi_\beta)$ under `adaptiveSwapPerm` (Section 6.2): if
$\psi \in \Psi(\pi_\beta)$ and $(x, y)$ is an equi-energy pair ($H(x) = H(y)$), then
`adaptiveSwapPerm ψ x y` also belongs to $\Psi(\pi_\beta)$. -/
theorem isEquiProbInvolution_adaptiveSwapPerm {S : Type*} [Fintype S] [DecidableEq S]
    {H : S → ℝ} {β : ℝ} {ψ : Equiv.Perm S} (hψ : IsEquiProbInvolution (gibbsDist H β) ψ)
    {x y : S} (hH : H x = H y) :
    IsEquiProbInvolution (gibbsDist H β) (adaptiveSwapPerm ψ x y) := by
  obtain ⟨hinv, hπeq⟩ := (isEquiProbInvolution_iff (gibbsDist H β) ψ).mp hψ
  rw [isEquiProbInvolution_iff]
  by_cases hfix : ψ x = x ∧ ψ y = y
  · rcases hfix with ⟨hx, hy⟩
    refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
    · by_cases hzx : z = x
      · subst hzx
        rw [adaptiveSwapPerm_apply_left hx hy, adaptiveSwapPerm_apply_right hx hy]
      · by_cases hzy : z = y
        · subst hzy
          rw [adaptiveSwapPerm_apply_right hx hy, adaptiveSwapPerm_apply_left hx hy]
        · have hψzx : ψ z ≠ x := fun h ↦ hzx (ψ.injective (h.trans hx.symm))
          have hψzy : ψ z ≠ y := fun h ↦ hzy (ψ.injective (h.trans hy.symm))
          rw [adaptiveSwapPerm_apply_of_ne hzx hzy, adaptiveSwapPerm_apply_of_ne hψzx hψzy, hinv z]
    · by_cases hzx : z = x
      · subst hzx
        rw [adaptiveSwapPerm_apply_left hx hy, gibbsDist_apply, gibbsDist_apply, hH]
      · by_cases hzy : z = y
        · subst hzy
          rw [adaptiveSwapPerm_apply_right hx hy, gibbsDist_apply, gibbsDist_apply, hH]
        · rw [adaptiveSwapPerm_apply_of_ne hzx hzy]
          exact hπeq z
  · rw [adaptiveSwapPerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hfix]
    exact ⟨hinv, hπeq⟩

end AdaptiveEquiEnergySwap

section SymmetrizedTargetDistribution

/-- Symmetrized Hamiltonian $G(x) = \frac{1}{2}(H(x) + H(-x))$ on a state space equipped with
involutive negation (Section 6.4, Equation (1145)). -/
noncomputable def symmetrizedHamiltonian {S : Type*} [InvolutiveNeg S] (H : S → ℝ) (x : S) : ℝ :=
  (1 / 2 : ℝ) * (H x + H (-x))

lemma symmetrizedHamiltonian_def {S : Type*} [InvolutiveNeg S] (H : S → ℝ) :
    symmetrizedHamiltonian H = fun x ↦ (1 / 2 : ℝ) * (H x + H (-x)) := by
  rfl

@[simp]
lemma symmetrizedHamiltonian_apply {S : Type*} [InvolutiveNeg S] (H : S → ℝ) (x : S) :
    symmetrizedHamiltonian H x = (1 / 2 : ℝ) * (H x + H (-x)) := by
  rfl

/-- Symmetry of $G$ under negation when negation is involutive: $G(-x) = G(x)$. -/
theorem symmetrizedHamiltonian_neg {S : Type*} [InvolutiveNeg S] (H : S → ℝ) (x : S) :
    symmetrizedHamiltonian H (-x) = symmetrizedHamiltonian H x := by
  simp [symmetrizedHamiltonian_apply, add_comm]

/-- Symmetrized Gibbs distribution $\mu_\beta(x) \propto e^{-\beta G(x)}$ associated with
`symmetrizedHamiltonian H` at inverse temperature $\beta$ (Section 6.4, Equation (1145)). -/
noncomputable def symmetrizedGibbsDist {S : Type*} [Fintype S] [InvolutiveNeg S]
    (H : S → ℝ) (β : ℝ) : S → ℝ :=
  gibbsDist (symmetrizedHamiltonian H) β

lemma symmetrizedGibbsDist_def {S : Type*} [Fintype S] [InvolutiveNeg S] (H : S → ℝ) (β : ℝ) :
    symmetrizedGibbsDist H β = gibbsDist (symmetrizedHamiltonian H) β := by
  rfl

@[simp]
lemma symmetrizedGibbsDist_apply {S : Type*} [Fintype S] [InvolutiveNeg S]
    (H : S → ℝ) (β : ℝ) (x : S) :
    symmetrizedGibbsDist H β x =
      Real.exp (-β * symmetrizedHamiltonian H x) /
        ∑ z : S, Real.exp (-β * symmetrizedHamiltonian H z) := by
  simp [symmetrizedGibbsDist_def, gibbsDist_apply]

/-- Symmetry of the symmetrized Gibbs distribution under negation:
$\mu_\beta(-x) = \mu_\beta(x)$. -/
theorem symmetrizedGibbsDist_neg {S : Type*} [Fintype S] [InvolutiveNeg S]
    (H : S → ℝ) (β : ℝ) (x : S) :
    symmetrizedGibbsDist H β (-x) = symmetrizedGibbsDist H β x := by
  rw [symmetrizedGibbsDist_apply, symmetrizedGibbsDist_apply, symmetrizedHamiltonian_neg]

/-- The symmetrized Gibbs distribution $\mu_\beta$ has full support on any nonempty finite state
space: $\mu_\beta \in \mathcal{P}(S)$. -/
theorem fullSupportProbDist_symmetrizedGibbsDist {S : Type*} [Fintype S] [Nonempty S]
    [InvolutiveNeg S] (H : S → ℝ) (β : ℝ) :
    FullSupportProbDist (symmetrizedGibbsDist H β) :=
  fullSupportProbDist_gibbsDist (symmetrizedHamiltonian H) β

/-- Negation `Equiv.neg S` ($x \mapsto -x$) is an equi-probability involution for the symmetrized
Gibbs distribution $\mu_\beta$: `Equiv.neg S ∈ Ψ(μ_β)` (Section 6.4, lines 1141–1147). -/
theorem isEquiProbInvolution_symmetrizedGibbsDist_neg {S : Type*} [Fintype S] [InvolutiveNeg S]
    (H : S → ℝ) (β : ℝ) :
    IsEquiProbInvolution (symmetrizedGibbsDist H β) (Equiv.neg S) := by
  rw [isEquiProbInvolution_iff]
  refine ⟨fun x ↦ neg_neg x, fun x ↦ ?_⟩
  rw [Equiv.neg_apply]
  exact (symmetrizedGibbsDist_neg H β x).symm

end SymmetrizedTargetDistribution

end Papers.arxiv_2411_08295
