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

public import Papers.arxiv_2402_14019.QuasiStationary
public import TauCeti.Probability.Process.PathLaw.FiniteMarginals

/-!
# Induced Visible Chain and Renewal-Excursion Reconstruction

Formalization of Section 4.2 of Pierre Collet and Servet Martínez, *"Maxentropy completion and
properties of some partially defined Stationary Markov chains"* (`arXiv:2402.14019`), constructing
the induced visible Markov chain $Q$ on $I$, the labyrinth entrance distribution $U_n(i)$, the
Bernoulli switching probabilities $\theta(i, j)$, and the renewal-excursion reconstruction $W$,
and proving Theorem 4.1 that $W$ and $X$ have the same law.

## Main declarations

* `Papers.arxiv_2402_14019.inducedVisibleMatrix`,
  `Papers.arxiv_2402_14019.inducedVisibleMatrix_isRowStochastic`,
  `Papers.arxiv_2402_14019.piHatI_isStationaryVec_inducedVisibleMatrix`: the induced visible
  transition matrix $Q(i, j) = P(i, j) + P(i, \mathcal{E})\widehat{\pi}_I(j)$ and its stationary
  distribution $\widehat{\pi}_I$.
* `Papers.arxiv_2402_14019.labyrinthEntranceDist`,
  `Papers.arxiv_2402_14019.switchingProb`,
  `Papers.arxiv_2402_14019.inducedVisibleMatrix_mul_switchingProb`,
  `Papers.arxiv_2402_14019.inducedVisibleMatrix_mul_one_sub_switchingProb`,
  `Papers.arxiv_2402_14019.sum_inducedVisibleMatrix_mul_one_sub_switchingProb_mul_entrance`:
  labyrinth entrance law and Bernoulli switching probabilities.
* `Papers.arxiv_2402_14019.reconstructed_interRenewal_prob_one`,
  `Papers.arxiv_2402_14019.reconstructed_interRenewal_prob_ge_two`,
  `Papers.arxiv_2402_14019.reconstructed_excursion_cylinder_joint`: geometric inter-renewal
  lengths and excursion cylinder factorization in the proof of Theorem 4.1.
* `Papers.arxiv_2402_14019.reconstructedInitialDist`,
  `Papers.arxiv_2402_14019.reconstructedKernel`,
  `Papers.arxiv_2402_14019.reconstructedChainLaw_eq_chainPathLaw`: Theorem 4.1
  showing that the renewal-excursion reconstruction $W$ has initial law $\pi$, one-step transition
  kernel $P$, and the exact same path law as $X$.

## Source correspondence

* Section 4.2, Equations–,,,,,,,, and Theorem 4.1.
-/

public section

namespace Papers.arxiv_2402_14019

open MeasureTheory ProbabilityTheory

section InducedVisibleChain

variable {I E : Type*}

/-- Induced visible transition matrix $Q(i, j) = P(i, j) + P(i, \mathcal{E})\widehat{\pi}_I(j)$
on $I$ (Section 4.2). -/
@[expose] noncomputable def inducedVisibleMatrix [Fintype I] [Fintype E]
    (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) (pi : I ⊕ E → ℝ) : Matrix I I ℝ :=
  fun i j ↦ blockII P i j + (∑ d : E, blockIE P i d) * piHatI pi j

theorem inducedVisibleMatrix_def [Fintype I] [Fintype E]
    (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) (pi : I ⊕ E → ℝ) :
    inducedVisibleMatrix P pi =
      fun i j ↦ blockII P i j + (∑ d : E, blockIE P i d) * piHatI pi j := rfl

@[simp]
theorem inducedVisibleMatrix_apply [Fintype I] [Fintype E]
    (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) (pi : I ⊕ E → ℝ) (i j : I) :
    inducedVisibleMatrix P pi i j =
      blockII P i j + (∑ d : E, blockIE P i d) * piHatI pi j := rfl

/-- Nonnegativity of the induced visible transition matrix $Q$. -/
theorem inducedVisibleMatrix_nonneg [Fintype I] [Fintype E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ}
    (hP : ∀ a b, 0 ≤ P a b) (hpi : ∀ a, 0 ≤ pi a) (i j : I) :
    0 ≤ inducedVisibleMatrix P pi i j := by
  rw [inducedVisibleMatrix_apply]
  refine add_nonneg (hP _ _) (mul_nonneg (Finset.sum_nonneg fun d _ ↦ hP _ _) ?_)
  exact mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun k _ ↦ hpi _)) (hpi _)

/-- Row sums of the induced visible matrix $Q$ equal $1$ (Section 4.2). -/
theorem inducedVisibleMatrix_rowSum_eq_one [Fintype I] [Fintype E] [Nonempty I]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ}
    (hP : IsStochasticMatrix P) (hpi : ∀ a, 0 < pi a) (i : I) :
    ∑ j : I, inducedVisibleMatrix P pi i j = 1 := by
  simp only [inducedVisibleMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [(piHatI_isPositiveDist hpi).2, mul_one]
  have hrow := hP.2 (.inl i)
  rw [Fintype.sum_sum_type] at hrow
  simpa [blockII_apply, blockIE_apply] using hrow

/-- The induced visible matrix $Q$ is row-stochastic (Section 4.2). -/
theorem inducedVisibleMatrix_isRowStochastic [Fintype I] [Fintype E] [Nonempty I]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ}
    (hP : IsStochasticMatrix P) (hpi : ∀ a, 0 < pi a) :
    IsStochasticMatrix (inducedVisibleMatrix P pi) :=
  ⟨inducedVisibleMatrix_nonneg hP.1 (fun a ↦ (hpi a).le),
    inducedVisibleMatrix_rowSum_eq_one hP hpi⟩

/-- $\widehat{\pi}_I$ is a stationary distribution for the induced visible chain $Q$
(Section 4.2). -/
theorem piHatI_isStationaryVec_inducedVisibleMatrix [Fintype I] [Fintype E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P pi)
    (hpi : IsProbDist pi) (hH1 : SatisfiesH1 P pi) :
    IsStationaryMeasure (inducedVisibleMatrix P pi) (piHatI pi) := by
  funext j
  change ∑ i : I, piHatI pi i * inducedVisibleMatrix P pi i j = piHatI pi j
  rcases eq_or_ne (piMassI pi) 0 with h0 | hne
  · have hj0 : pi (.inl j) = 0 :=
      le_antisymm (h0 ▸ Finset.single_le_sum (fun r _ ↦ hpi.1 (.inl r)) (Finset.mem_univ j))
        (hpi.1 (.inl j))
    simp [piHatI_apply, h0, hj0]
  simp only [inducedVisibleMatrix_apply, mul_add, Finset.sum_add_distrib]
  have hblockII :
      ∑ i : I, piHatI pi i * blockII P i j =
        (piMassI pi)⁻¹ * ∑ i : I, pi (.inl i) * blockII P i j := by
    simp only [piHatI_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hblockII, piI_vecMul_blockII_eq hstat hpi hH1 j]
  have hmass_exit :
      ∑ i : I, piHatI pi i * ∑ d : E, blockIE P i d = piMassE pi := by
    have hsplit : ∀ i : I,
        piHatI pi i * ∑ d : E, blockIE P i d =
          piHatI pi i * (1 - ∑ k : I, blockII P i k) := by
      intro i
      have hrow := hP.2 (.inl i)
      rw [Fintype.sum_sum_type] at hrow
      have hsub : ∑ d : E, blockIE P i d = 1 - ∑ k : I, blockII P i k := by
        simp only [blockII_apply, blockIE_apply] at hrow ⊢
        linarith
      rw [hsub]
    simp_rw [hsplit, mul_sub, mul_one, Finset.sum_sub_distrib]
    have hsum1 : ∑ i : I, piHatI pi i = 1 := by
      simp only [piHatI_apply, ← Finset.mul_sum, ← piMassI_def]
      exact inv_mul_cancel₀ hne
    have hsum2 : ∑ i : I, piHatI pi i * ∑ k : I, blockII P i k = piMassI pi := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcol : ∀ k : I,
          ∑ i : I, piHatI pi i * blockII P i k =
            (piMassI pi)⁻¹ * ∑ i : I, pi (.inl i) * blockII P i k := by
        intro k
        simp only [piHatI_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      simp_rw [hcol, piI_vecMul_blockII_eq hstat hpi hH1, ← Finset.mul_sum, ← piMassI_def]
      exact inv_mul_cancel_left₀ hne _
    rw [hsum1, hsum2, ← piMassI_add_piMassE_eq_one hpi]
    ring
  have hgroup :
      ∑ i : I, piHatI pi i * ((∑ d : E, blockIE P i d) * piHatI pi j) =
        (∑ i : I, piHatI pi i * ∑ d : E, blockIE P i d) * piHatI pi j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hgroup, hmass_exit]
  simp only [piHatI_apply]
  field_simp [hne]
  rw [piMassI_add_piMassE_eq_one hpi, mul_one]

end InducedVisibleChain

section EntranceAndSwitching

variable {I E : Type*}

/-- Conditional labyrinth entrance distribution
$\mathbb{P}(U_n(i) = d) = P(i, d) / P(i, \mathcal{E})$ (Equation `\label{eqc0}`). -/
@[expose] noncomputable def labyrinthEntranceDist [Fintype E]
    (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) (i : I) (d : E) : ℝ :=
  blockIE P i d / ∑ e : E, blockIE P i e

theorem labyrinthEntranceDist_def [Fintype E]
    (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) (i : I) (d : E) :
    labyrinthEntranceDist P i d = blockIE P i d / ∑ e : E, blockIE P i e := rfl

@[simp]
theorem labyrinthEntranceDist_apply [Fintype E]
    (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) (i : I) (d : E) :
    labyrinthEntranceDist P i d = blockIE P i d / ∑ e : E, blockIE P i e := rfl

/-- Nonnegativity of the labyrinth entrance distribution. -/
theorem labyrinthEntranceDist_nonneg [Fintype E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : ∀ a b, 0 ≤ P a b) (i : I) (d : E) :
    0 ≤ labyrinthEntranceDist P i d :=
  div_nonneg (hP _ _) (Finset.sum_nonneg fun _ _ ↦ hP _ _)

/-- The conditional labyrinth entrance law sums to $1$ whenever $P(i, \mathcal{E}) > 0$
(Equation `\label{eqc0}`). -/
theorem labyrinthEntranceDist_sum_eq_one [Fintype E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {i : I} (hpos : 0 < ∑ _e : E, blockIE P i _e) :
    ∑ d : E, labyrinthEntranceDist P i d = 1 := by
  simp only [labyrinthEntranceDist_apply, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- Bernoulli switching probability $\theta(i, j) = P(i, j) / Q(i, j)$ between direct $I \to I$
transitions and labyrinth excursions (Equation `\label{eqtheta}`). -/
@[expose] noncomputable def switchingProb [Fintype I] [Fintype E]
    (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) (pi : I ⊕ E → ℝ) (i j : I) : ℝ :=
  blockII P i j / inducedVisibleMatrix P pi i j

theorem switchingProb_def [Fintype I] [Fintype E]
    (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) (pi : I ⊕ E → ℝ) (i j : I) :
    switchingProb P pi i j = blockII P i j / inducedVisibleMatrix P pi i j := rfl

@[simp]
theorem switchingProb_apply [Fintype I] [Fintype E]
    (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) (pi : I ⊕ E → ℝ) (i j : I) :
    switchingProb P pi i j = blockII P i j / inducedVisibleMatrix P pi i j := rfl

/-- Nonnegativity of the switching probability $\theta(i, j)$. -/
theorem switchingProb_nonneg [Fintype I] [Fintype E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ}
    (hP : ∀ a b, 0 ≤ P a b) (hpi : ∀ a, 0 ≤ pi a) (i j : I) :
    0 ≤ switchingProb P pi i j :=
  div_nonneg (hP _ _) (inducedVisibleMatrix_nonneg hP hpi i j)

/-- Upper bound $\theta(i, j) \le 1$. -/
theorem switchingProb_le_one [Fintype I] [Fintype E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ}
    (hP : ∀ a b, 0 ≤ P a b) (hpi : ∀ a, 0 ≤ pi a) (i j : I) :
    switchingProb P pi i j ≤ 1 := by
  rw [switchingProb_apply]
  rcases (inducedVisibleMatrix_nonneg hP hpi i j).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    norm_num
  · rw [div_le_one hpos, inducedVisibleMatrix_apply, le_add_iff_nonneg_right]
    refine mul_nonneg (Finset.sum_nonneg fun d _ ↦ hP _ _) ?_
    exact mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun k _ ↦ hpi _)) (hpi _)

/-- Direct transition factorization $Q(i, j)\theta(i, j) = P(i, j)$ (Section 4.2). -/
theorem inducedVisibleMatrix_mul_switchingProb [Fintype I] [Fintype E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ}
    (hP : ∀ a b, 0 ≤ P a b) (hpi : ∀ a, 0 ≤ pi a) (i j : I) :
    inducedVisibleMatrix P pi i j * switchingProb P pi i j = blockII P i j := by
  rcases (inducedVisibleMatrix_nonneg hP hpi i j).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    have hnonneg : 0 ≤ blockII P i j := hP (.inl i) (.inl j)
    have hle : blockII P i j ≤ inducedVisibleMatrix P pi i j := by
      rw [inducedVisibleMatrix_apply, le_add_iff_nonneg_right]
      refine mul_nonneg (Finset.sum_nonneg fun d _ ↦ hP _ _) ?_
      exact mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun k _ ↦ hpi _)) (hpi _)
    linarith
  · rw [switchingProb_apply, mul_div_cancel₀ _ hpos.ne']

/-- Excursion transition factorization $Q(i, j)(1 - \theta(i, j)) =
P(i, \mathcal{E})\widehat{\pi}_I(j)$ (Section 4.2). -/
theorem inducedVisibleMatrix_mul_one_sub_switchingProb [Fintype I] [Fintype E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ}
    (hP : ∀ a b, 0 ≤ P a b) (hpi : ∀ a, 0 ≤ pi a) (i j : I) :
    inducedVisibleMatrix P pi i j * (1 - switchingProb P pi i j) =
      (∑ d : E, blockIE P i d) * piHatI pi j := by
  calc
    inducedVisibleMatrix P pi i j * (1 - switchingProb P pi i j)
      = inducedVisibleMatrix P pi i j -
          inducedVisibleMatrix P pi i j * switchingProb P pi i j := by ring
    _ = inducedVisibleMatrix P pi i j - blockII P i j := by
          rw [inducedVisibleMatrix_mul_switchingProb hP hpi i j]
    _ = (∑ d : E, blockIE P i d) * piHatI pi j := by
          rw [inducedVisibleMatrix_apply]
          ring

/-- Equation and line 1366: marginalizing over the re-entry state $j \in I$
recovers $P(i, d)$, and weighting by $\widehat{\pi}_I(i)$ recovers $\pi(d)$. -/
theorem sum_inducedVisibleMatrix_mul_one_sub_switchingProb_mul_entrance [Fintype I] [Fintype E]
    [Nonempty I] {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ}
    (hP : ∀ a b, 0 ≤ P a b) (hpi : ∀ a, 0 < pi a) (i : I) (d : E) :
    ∑ j : I,
        inducedVisibleMatrix P pi i j * (1 - switchingProb P pi i j) *
          labyrinthEntranceDist P i d =
      blockIE P i d := by
  simp_rw [inducedVisibleMatrix_mul_one_sub_switchingProb hP (fun a ↦ (hpi a).le) i]
  have hfactor :
      ∑ j : I, (∑ e : E, blockIE P i e) * piHatI pi j * labyrinthEntranceDist P i d =
        (∑ j : I, piHatI pi j) * ((∑ e : E, blockIE P i e) * labyrinthEntranceDist P i d) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfactor, (piHatI_isPositiveDist hpi).2, one_mul, labyrinthEntranceDist_apply]
  rcases (Finset.sum_nonneg (s := (Finset.univ : Finset E))
      fun e _ ↦ hP (.inl i) (.inr e)).eq_or_lt with h0 | hpos
  · have hsum0 : ∑ e : E, blockIE P i e = 0 := h0.symm
    have hd0 : blockIE P i d = 0 :=
      le_antisymm (hsum0 ▸ Finset.single_le_sum (fun e _ ↦ hP (.inl i) (.inr e))
        (Finset.mem_univ d)) (hP (.inl i) (.inr d))
    rw [hsum0, hd0, zero_mul]
  · exact mul_div_cancel₀ _ hpos.ne'

end EntranceAndSwitching

section RenewalExcursionIdentities

variable {I E : Type*}

/-- Inter-renewal probability $\mathbb{P}(S_{n+1} - S_n = 1) = \pi(I)$ in the proof of
Theorem 4.1 (line 1501). -/
theorem reconstructed_interRenewal_prob_one [Fintype I] [Fintype E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ}
    (hP : ∀ a b, 0 ≤ P a b) (hstat : IsStationaryMeasure P pi)
    (hpi : IsProbDist pi) (hH1 : SatisfiesH1 P pi) :
    ∑ i : I, ∑ j : I,
        piHatI pi i * inducedVisibleMatrix P pi i j * switchingProb P pi i j =
      piMassI pi := by
  have hterm : ∀ i j : I,
      piHatI pi i * inducedVisibleMatrix P pi i j * switchingProb P pi i j =
        piHatI pi i * blockII P i j := by
    intro i j
    rw [mul_assoc, inducedVisibleMatrix_mul_switchingProb hP hpi.1 i j]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hcol : ∀ j : I,
      ∑ i : I, piHatI pi i * blockII P i j =
        (piMassI pi)⁻¹ * ∑ i : I, pi (.inl i) * blockII P i j := by
    intro j
    simp only [piHatI_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hcol, piI_vecMul_blockII_eq hstat hpi hH1, ← Finset.mul_sum, ← piMassI_def]
  rcases eq_or_ne (piMassI pi) 0 with h0 | hne
  · simp [h0]
  · exact inv_mul_cancel_left₀ hne _

/-- Inter-renewal probability $\mathbb{P}(S_{n+1} - S_n = m) = \pi(I)\pi(\mathcal{E})^{m-1}$
for $m \ge 2$ in the proof of Theorem 4.1 (lines 1504–1510). -/
theorem reconstructed_interRenewal_prob_ge_two [Fintype I] [Fintype E] [Nonempty I]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ}
    (hP : ∀ a b, 0 ≤ P a b) (hstat : IsStationaryMeasure P pi)
    (hpi : IsPositiveDist pi) (hH2 : SatisfiesH2 P pi) {m : ℕ} (hm : 2 ≤ m) :
    ∑ i : I, ∑ d : E, ∑ j : I,
        piHatI pi i * inducedVisibleMatrix P pi i j * (1 - switchingProb P pi i j) *
          labyrinthEntranceDist P i d * ((piMassE pi) ^ (m - 2) * piMassI pi) =
      piMassI pi * (piMassE pi) ^ (m - 1) := by
  have hinner : ∀ i : I, ∀ d : E,
      (∑ j : I,
        piHatI pi i * inducedVisibleMatrix P pi i j * (1 - switchingProb P pi i j) *
          labyrinthEntranceDist P i d * ((piMassE pi) ^ (m - 2) * piMassI pi)) =
        piHatI pi i * blockIE P i d * ((piMassE pi) ^ (m - 2) * piMassI pi) := by
    intro i d
    have h1 :
        (∑ j : I,
          piHatI pi i * inducedVisibleMatrix P pi i j * (1 - switchingProb P pi i j) *
            labyrinthEntranceDist P i d * ((piMassE pi) ^ (m - 2) * piMassI pi)) =
          piHatI pi i *
            (∑ j : I, inducedVisibleMatrix P pi i j * (1 - switchingProb P pi i j) *
              labyrinthEntranceDist P i d) * ((piMassE pi) ^ (m - 2) * piMassI pi) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, sum_inducedVisibleMatrix_mul_one_sub_switchingProb_mul_entrance hP hpi.1 i d]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hI_pos : 0 < piMassI pi := piMassI_pos hpi.1
  have hd_sum : ∀ d : E,
      (∑ i : I, piHatI pi i * blockIE P i d * ((piMassE pi) ^ (m - 2) * piMassI pi)) =
        pi (.inr d) * ((piMassE pi) ^ (m - 2) * piMassI pi) := by
    intro d
    have h2 :
        (∑ i : I, piHatI pi i * blockIE P i d * ((piMassE pi) ^ (m - 2) * piMassI pi)) =
          ((piMassI pi)⁻¹ * ∑ i : I, pi (.inl i) * blockIE P i d) *
            ((piMassE pi) ^ (m - 2) * piMassI pi) := by
      simp only [piHatI_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h2, ← piE_eq_inv_piMassI_mul hstat hpi.isProbDist hH2 hI_pos.ne' d]
  simp_rw [hd_sum, ← Finset.sum_mul, piMassE_def]
  have hm_split : m - 1 = (m - 2) + 1 := by omega
  rw [hm_split, pow_succ]
  ring

/-- Excursion cylinder joint product identity in the proof of Theorem 4.1 (lines 1599–1627):
given an excursion exiting $I$ from $a_{-k} \in I$ into $a_{-k+1}, \dots, a_0 \in \mathcal{E}$
($k = m + 1 \ge 1$) and re-entering $I$ at $b \in I$, the renewal-excursion joint weight equals
$\pi(a_{-k})\,\pi(b)\,\prod_{l=0}^{k-1} P(a_{-k+l}, a_{-k+l+1})$. -/
theorem reconstructed_excursion_cylinder_joint [Fintype I] [Fintype E] [Nonempty I]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ}
    (hP : ∀ a b, 0 ≤ P a b) (hpi : IsPositiveDist pi)
    (m : ℕ) (a_vis : I) (a_lab : Fin (m + 1) → E) (b : I) :
    let path : Fin (m + 2) → I ⊕ E :=
      Fin.cases (.inl a_vis) (fun r ↦ .inr (a_lab r))
    pi (.inl a_vis) *
      (∑ j : I, inducedVisibleMatrix P pi a_vis j * (1 - switchingProb P pi a_vis j) *
        labyrinthEntranceDist P a_vis (a_lab 0)) *
      (∏ r : Fin m, P (path ⟨r.1 + 1, by omega⟩) (path ⟨r.1 + 2, by omega⟩)) *
      (piHatI pi b * piMassI pi) =
      pi (.inl a_vis) * pi (.inl b) *
        ∏ l : Fin (m + 1), P (path l.castSucc) (path l.succ) := by
  intro path
  have hsum := sum_inducedVisibleMatrix_mul_one_sub_switchingProb_mul_entrance
    hP hpi.1 a_vis (a_lab 0)
  rw [hsum]
  have hprod_split :
      ∏ l : Fin (m + 1), P (path l.castSucc) (path l.succ) =
        blockIE P a_vis (a_lab 0) *
          ∏ r : Fin m, P (path ⟨r.1 + 1, by omega⟩) (path ⟨r.1 + 2, by omega⟩) := by
    rw [Fin.prod_univ_succ]
    rfl
  have hI_pos : 0 < piMassI pi := piMassI_pos hpi.1
  simp only [hprod_split, piHatI_apply]
  field_simp [hI_pos.ne']

end RenewalExcursionIdentities

section Theorem4_1

variable {I E : Type*}

/-- Time-$0$ distribution of the reconstructed process $W_0 \sim \pi(I)\widehat{\pi}_I +
\pi(\mathcal{E})\widehat{\pi}_{\mathcal{E}}$ (Section 4.2, line 1394). -/
@[expose] noncomputable def reconstructedInitialDist [Fintype I] [Fintype E]
    (pi : I ⊕ E → ℝ) : I ⊕ E → ℝ :=
  Sum.elim (fun i ↦ piMassI pi * piHatI pi i) (fun d ↦ piMassE pi * piHatE pi d)

theorem reconstructedInitialDist_def [Fintype I] [Fintype E] (pi : I ⊕ E → ℝ) :
    reconstructedInitialDist pi =
      Sum.elim (fun i ↦ piMassI pi * piHatI pi i) (fun d ↦ piMassE pi * piHatE pi d) := rfl

@[simp]
theorem reconstructedInitialDist_apply_inl [Fintype I] [Fintype E] (pi : I ⊕ E → ℝ) (i : I) :
    reconstructedInitialDist pi (.inl i) = piMassI pi * piHatI pi i := rfl

@[simp]
theorem reconstructedInitialDist_apply_inr [Fintype I] [Fintype E] (pi : I ⊕ E → ℝ) (d : E) :
    reconstructedInitialDist pi (.inr d) = piMassE pi * piHatE pi d := rfl

/-- The time-$0$ distribution of $W$ equals $\pi$ (Section 4.2, line 1394). -/
theorem reconstructedInitialDist_eq_pi [Fintype I] [Fintype E] [Nonempty I] [Nonempty E]
    {pi : I ⊕ E → ℝ} (hpi : ∀ a, 0 < pi a) :
    reconstructedInitialDist pi = pi := by
  ext a
  have hI_pos : 0 < piMassI pi := piMassI_pos hpi
  have hE_pos : 0 < piMassE pi := piMassE_pos hpi
  cases a with
  | inl i =>
    simp only [reconstructedInitialDist_apply_inl, piHatI_apply]
    exact mul_inv_cancel_left₀ hI_pos.ne' _
  | inr d =>
    simp only [reconstructedInitialDist_apply_inr, piHatE_apply]
    exact mul_inv_cancel_left₀ hE_pos.ne' _

section RenewalExcursionProcess

variable {I E : Type*}

/-- Single renewal stage $(Y_n, Y_{n+1}, G_n, Z^n)$ in Section 4.2, recording the current and next
visible states, the Bernoulli switching indicator $G_n(Y_n, Y_{n+1})$, and the labyrinth excursion
trajectory $Z^n$ starting from $Z^n_0 = \mathrm{inr}(U_n(Y_n))$. -/
abbrev RenewalStage (I E : Type*) := I × I × Bool × (ℕ → I ⊕ E)

/-- Sample space $(Z', (Y_n, Y_{n+1}, G_n, Z^n)_{n \ge 0})$ supporting the renewal-excursion
construction of Section 4.2. -/
abbrev ReconstructionSample (I E : Type*) := (ℕ → I ⊕ E) × (ℕ → RenewalStage I E)

/-- First hitting time $\tau_I(z) = \inf\{k \ge 1 \mid z_k \in I\}$ of the visible set $I$
(defaulting to `1` on trajectories that never visit $I$). -/
@[expose] noncomputable def firstHitI (z : ℕ → I ⊕ E) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft then Nat.find h else 1

theorem firstHitI_def (z : ℕ → I ⊕ E) :
    firstHitI z = by
      classical
      exact if h : ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft then Nat.find h else 1 := rfl

theorem one_le_firstHitI (z : ℕ → I ⊕ E) : 1 ≤ firstHitI z := by
  classical
  unfold firstHitI
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

theorem firstHitI_eq_of_isLeft {z : ℕ → I ⊕ E} {k : ℕ} (hk : 1 ≤ k)
    (hright : ∀ j, 1 ≤ j → j < k → (z j).isRight) (hleft : (z k).isLeft) :
    firstHitI z = k := by
  classical
  unfold firstHitI
  have hex : ∃ m : ℕ, 1 ≤ m ∧ (z m).isLeft := ⟨k, hk, hleft⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  refine le_antisymm (Nat.find_min' hex ⟨hk, hleft⟩) ?_
  by_contra hlt
  push Not at hlt
  have hspec := Nat.find_spec hex
  have hr := hright (Nat.find hex) hspec.1 hlt
  cases hzf : z (Nat.find hex) <;> simp [hzf] at hr hspec

theorem isRight_of_lt_firstHitI {z : ℕ → I ⊕ E} {j : ℕ} (hj1 : 1 ≤ j) (hjk : j < firstHitI z) :
    (z j).isRight := by
  classical
  unfold firstHitI at hjk
  split_ifs at hjk with h
  · have hnot := Nat.find_min h hjk
    cases hzj : z j with
    | inl val =>
      exfalso
      exact hnot ⟨hj1, by simp [hzj]⟩
    | inr val => simp
  · cases hzj : z j with
    | inl val =>
      exfalso
      exact h ⟨j, hj1, by simp [hzj]⟩
    | inr val => simp

theorem isLeft_firstHitI_of_ne_one {z : ℕ → I ⊕ E} (hne : firstHitI z ≠ 1) :
    (z (firstHitI z)).isLeft := by
  classical
  by_cases h : ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft
  · have hval : firstHitI z = Nat.find h := by
      unfold firstHitI
      exact dite_eq_left_of_eq_true (eq_true h)
    rw [hval]
    exact (Nat.find_spec h).2
  · exfalso
    apply hne
    unfold firstHitI
    exact dite_eq_right_of_eq_false (eq_false h)

theorem lt_firstHitI_of_isRight_of_exists {z : ℕ → I ⊕ E} {B : ℕ}
    (hex : ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft)
    (hall : ∀ j, 1 ≤ j → j ≤ B → (z j).isRight) :
    B < firstHitI z := by
  classical
  have hval : firstHitI z = Nat.find hex := by
    unfold firstHitI
    exact dite_eq_left_of_eq_true (eq_true hex)
  rw [hval]
  by_contra hle
  push Not at hle
  have hspec := Nat.find_spec hex
  have hr := hall (Nat.find hex) hspec.1 hle
  cases hzf : z (Nat.find hex) <;> simp [hzf] at hr hspec

/-- Recursive renewal times $(S_n : n \ge 0)$ of visits of $W$ to the visible set $I$:
$S_0 = \tau' - 1$, $S_{n+1} = S_n + 1$ when $G_n = \mathrm{true}$, and
$S_{n+1} = S_n + \tau^n + 1$ when $G_n = \mathrm{false}$ (since $Z^n_0 = U_n(Y_n) \in \mathcal{E}$
and $\tau^n = \inf\{k \ge 1 \mid Z^n_k \in I\}$; Section 4.2, lines 1384, 1405–1414, 1505). -/
@[expose] noncomputable def renewalTime : ℕ → (ℕ → I ⊕ E) → (ℕ → RenewalStage I E) → ℕ
  | 0, z', _ => firstHitI z' - 1
  | n + 1, z', stages =>
      if (stages n).2.2.1 then renewalTime n z' stages + 1
      else renewalTime n z' stages + firstHitI (stages n).2.2.2 + 1

theorem renewalTime_zero (z' : ℕ → I ⊕ E) (stages : ℕ → RenewalStage I E) :
    renewalTime 0 z' stages = firstHitI z' - 1 := rfl

theorem renewalTime_succ (n : ℕ) (z' : ℕ → I ⊕ E) (stages : ℕ → RenewalStage I E) :
    renewalTime (n + 1) z' stages =
      if (stages n).2.2.1 then renewalTime n z' stages + 1
      else renewalTime n z' stages + firstHitI (stages n).2.2.2 + 1 := rfl

theorem renewalTime_strictMono (z' : ℕ → I ⊕ E) (stages : ℕ → RenewalStage I E) :
    StrictMono (fun n ↦ renewalTime n z' stages) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  change renewalTime n z' stages < renewalTime (n + 1) z' stages
  simp only [renewalTime]
  split_ifs <;> omega

theorem le_renewalTime (n : ℕ) (z' : ℕ → I ⊕ E) (stages : ℕ → RenewalStage I E) :
    n ≤ renewalTime n z' stages := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hlt : renewalTime n z' stages < renewalTime (n + 1) z' stages :=
      renewalTime_strictMono z' stages (Nat.lt_succ_self n)
    omega

theorem exists_renewalTime_interval {t : ℕ} {z' : ℕ → I ⊕ E}
    {stages : ℕ → RenewalStage I E} (ht : renewalTime 0 z' stages ≤ t) :
    ∃ n : ℕ, renewalTime n z' stages ≤ t ∧ t < renewalTime (n + 1) z' stages := by
  have hle := le_renewalTime (t + 1) z' stages
  have hex : ∃ m : ℕ, t < renewalTime (m + 1) z' stages := ⟨t, by omega⟩
  classical
  let m := Nat.find hex
  refine ⟨m, ?_, Nat.find_spec hex⟩
  cases hm : m with
  | zero => exact ht
  | succ k =>
    have hlt : k < m := by omega
    have hnot := Nat.find_min hex hlt
    exact not_lt.mp hnot

theorem renewalTime_interval_unique {n m t : ℕ} {z' : ℕ → I ⊕ E}
    {stages : ℕ → RenewalStage I E}
    (hn1 : renewalTime n z' stages ≤ t) (hn2 : t < renewalTime (n + 1) z' stages)
    (hm1 : renewalTime m z' stages ≤ t) (hm2 : t < renewalTime (m + 1) z' stages) :
    n = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := (renewalTime_strictMono z' stages).monotone (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_eq_add_one] at hle
    omega
  · have hle := (renewalTime_strictMono z' stages).monotone (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_eq_add_one] at hle
    omega

/-- Spliced renewal-excursion process $W = (W_t : t \ge 0)$ on $I \sqcup \mathcal{E}$ constructed
from the initial killed excursion $Z'$ and the renewal stages $(Y_n, Y_{n+1}, G_n, Z^n)_{n \ge 0}$
(Section 4.2, lines 1384, 1405–1414). -/
noncomputable def reconstructedProcess (t : ℕ) (ω : ReconstructionSample I E) : I ⊕ E := by
  classical
  exact if ht : t < renewalTime 0 ω.1 ω.2 then
    ω.1 (t + 1)
  else
    let n := Nat.find (exists_renewalTime_interval (not_lt.mp ht))
    if t = renewalTime n ω.1 ω.2 then .inl (ω.2 n).1
    else (ω.2 n).2.2.2 (t - renewalTime n ω.1 ω.2 - 1)

theorem reconstructedProcess_lt_renewalTime_zero {t : ℕ} {ω : ReconstructionSample I E}
    (ht : t < renewalTime 0 ω.1 ω.2) :
    reconstructedProcess t ω = ω.1 (t + 1) := by
  classical
  simp [reconstructedProcess, ht]

/-- At each renewal time $S_n$, the spliced process $W$ visits the visible state $Y_n$
(Equation `\label{eqsecond}`). -/
theorem reconstructedProcess_renewalTime (n : ℕ) (ω : ReconstructionSample I E) :
    reconstructedProcess (renewalTime n ω.1 ω.2) ω = .inl (ω.2 n).1 := by
  classical
  have hge : renewalTime 0 ω.1 ω.2 ≤ renewalTime n ω.1 ω.2 :=
    (renewalTime_strictMono ω.1 ω.2).monotone (Nat.zero_le n)
  have hnot : ¬ renewalTime n ω.1 ω.2 < renewalTime 0 ω.1 ω.2 := not_lt.mpr hge
  simp only [reconstructedProcess, dite_eq_right_of_eq_false (eq_false hnot)]
  have hspec := Nat.find_spec (exists_renewalTime_interval hge)
  have hlt_succ : renewalTime n ω.1 ω.2 < renewalTime (n + 1) ω.1 ω.2 :=
    renewalTime_strictMono ω.1 ω.2 (Nat.lt_succ_self n)
  have heq_idx :
      Nat.find (exists_renewalTime_interval hge) = n :=
    renewalTime_interval_unique hspec.1 hspec.2 le_rfl hlt_succ
  simp [heq_idx]

theorem reconstructedProcess_between_renewalTime {n t : ℕ} {ω : ReconstructionSample I E}
    (ht1 : renewalTime n ω.1 ω.2 < t) (ht2 : t < renewalTime (n + 1) ω.1 ω.2) :
    reconstructedProcess t ω = (ω.2 n).2.2.2 (t - renewalTime n ω.1 ω.2 - 1) := by
  classical
  have h0le : renewalTime 0 ω.1 ω.2 ≤ renewalTime n ω.1 ω.2 :=
    (renewalTime_strictMono ω.1 ω.2).monotone (Nat.zero_le n)
  have hnot : ¬ t < renewalTime 0 ω.1 ω.2 := not_lt.mpr (le_trans h0le ht1.le)
  simp only [reconstructedProcess, dite_eq_right_of_eq_false (eq_false hnot)]
  have hspec := Nat.find_spec (exists_renewalTime_interval (not_lt.mp hnot))
  have heq_idx :
      Nat.find (exists_renewalTime_interval (not_lt.mp hnot)) = n :=
    renewalTime_interval_unique hspec.1 hspec.2 ht1.le ht2
  simp [heq_idx, ht1.ne']

theorem reconstructedProcess_of_ge_renewalTime_zero {t : ℕ} {ω : ReconstructionSample I E}
    (ht : renewalTime 0 ω.1 ω.2 ≤ t) :
    reconstructedProcess t ω =
      let n := Nat.find (exists_renewalTime_interval ht)
      if t = renewalTime n ω.1 ω.2 then .inl (ω.2 n).1
      else (ω.2 n).2.2.2 (t - renewalTime n ω.1 ω.2 - 1) := by
  classical
  have hnot : ¬ t < renewalTime 0 ω.1 ω.2 := not_lt.mpr ht
  simp only [reconstructedProcess, dite_eq_right_of_eq_false (eq_false hnot)]

/-- Bernoulli probability measure on `Bool` with success probability `p`. -/
noncomputable def bernoulliMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

theorem bernoulliMeasure_singleton_true (p : ℝ) :
    bernoulliMeasure p {true} = ENNReal.ofReal p := by
  simp [bernoulliMeasure, Measure.dirac_apply' _ (measurableSet_singleton true)]

theorem bernoulliMeasure_singleton_false (p : ℝ) :
    bernoulliMeasure p {false} = ENNReal.ofReal (1 - p) := by
  simp [bernoulliMeasure, Measure.dirac_apply' _ (measurableSet_singleton false)]

/-- Normalized labyrinth entrance distribution $P(i, d) / P(i, \mathcal{E})$ when
$P(i, \mathcal{E}) > 0$, extended by a point mass on $\mathcal{E}$ when
$P(i, \mathcal{E}) = 0$ (where switching to $\mathcal{E}$ has probability $0$). -/
noncomputable def entranceOrDefaultDist [Fintype E] [Nonempty E]
    (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) (i : I) (d : E) : ℝ := by
  classical
  exact if 0 < ∑ e : E, blockIE P i e then labyrinthEntranceDist P i d
  else if d = Classical.arbitrary E then 1 else 0

theorem entranceOrDefaultDist_def [Fintype E] [Nonempty E]
    (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) (i : I) (d : E) :
    entranceOrDefaultDist P i d = by
      classical
      exact if 0 < ∑ e : E, blockIE P i e then labyrinthEntranceDist P i d
      else if d = Classical.arbitrary E then 1 else 0 := by
  rw [entranceOrDefaultDist]

/-- Law of a labyrinth excursion $Z^n(U_n(i))$ starting from $Z^n_0 = \mathrm{inr}(U_n(i))$
under transition matrix $P$. -/
noncomputable def excursionLawFrom [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) (i : I) :
    Measure (ℕ → I ⊕ E) :=
  chainPathLaw hP (Sum.elim 0 (entranceOrDefaultDist P i))

/-- Conditional law of a renewal stage $(i, Y_{n+1}, G_n, Z^n)$ given $Y_n = i$. -/
noncomputable def stageStepMeasure [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    [Nonempty E] {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    (pi : I ⊕ E → ℝ) (i : I) : Measure (RenewalStage I E) :=
  Measure.sum fun j : I ↦
    ENNReal.ofReal (inducedVisibleMatrix P pi i j) •
      ((Measure.dirac i).prod ((Measure.dirac j).prod
        ((bernoulliMeasure (switchingProb P pi i j)).prod (excursionLawFrom hP i))))

/-- Initial stage law for $(Y_0, Y_1, G_0, Z^0)$ with $Y_0 \sim \widehat{\pi}_I$. -/
noncomputable def initStageMeasure [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    [Nonempty E] {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    (pi : I ⊕ E → ℝ) : Measure (RenewalStage I E) :=
  Measure.sum fun i : I ↦ ENNReal.ofReal (piHatI pi i) • stageStepMeasure hP pi i

/-- Markov transition kernel advancing $(Y_n, Y_{n+1}, G_n, Z^n) \mapsto
(Y_{n+1}, Y_{n+2}, G_{n+1}, Z^{n+1})$. -/
noncomputable def stageKernel [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) (pi : I ⊕ E → ℝ) :
    Kernel (RenewalStage I E) (RenewalStage I E) :=
  (Kernel.ofFunOfCountable (stageStepMeasure hP pi)).comap
    (fun σ : RenewalStage I E ↦ σ.2.1) (measurable_fst.comp measurable_snd)

/-- Law of the initial killed excursion $Z'$ started at $Z'_0 \sim \widehat{\pi}_{\mathcal{E}}$. -/
noncomputable def initialExcursionLaw [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) (pi : I ⊕ E → ℝ) :
    Measure (ℕ → I ⊕ E) :=
  chainPathLaw hP (Sum.elim 0 (piHatE pi))

theorem excursionLawFrom_def [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) (i : I) :
    excursionLawFrom hP i = chainPathLaw hP (Sum.elim 0 (entranceOrDefaultDist P i)) := by
  rw [excursionLawFrom]

theorem stageStepMeasure_def [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    [Nonempty E] {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    (pi : I ⊕ E → ℝ) (i : I) :
    stageStepMeasure hP pi i = Measure.sum fun j : I ↦
      ENNReal.ofReal (inducedVisibleMatrix P pi i j) •
        ((Measure.dirac i).prod ((Measure.dirac j).prod
          ((bernoulliMeasure (switchingProb P pi i j)).prod (excursionLawFrom hP i)))) := by
  rw [stageStepMeasure]

theorem initStageMeasure_def [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    [Nonempty E] {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    (pi : I ⊕ E → ℝ) :
    initStageMeasure hP pi =
      Measure.sum fun i : I ↦ ENNReal.ofReal (piHatI pi i) • stageStepMeasure hP pi i := by
  rw [initStageMeasure]

theorem stageKernel_def [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) (pi : I ⊕ E → ℝ) :
    stageKernel hP pi = (Kernel.ofFunOfCountable (stageStepMeasure hP pi)).comap
      (fun σ : RenewalStage I E ↦ σ.2.1) (measurable_fst.comp measurable_snd) := by
  rw [stageKernel]

theorem initialExcursionLaw_def [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) (pi : I ⊕ E → ℝ) :
    initialExcursionLaw hP pi = chainPathLaw hP (Sum.elim 0 (piHatE pi)) := by
  rw [initialExcursionLaw]

theorem bernoulliMeasure_isProbability {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliMeasure p) where
  measure_univ := by
    simp only [bernoulliMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

theorem entranceOrDefaultDist_nonneg [Fintype E] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : ∀ a b, 0 ≤ P a b) (i : I) (d : E) :
    0 ≤ entranceOrDefaultDist P i d := by
  classical
  unfold entranceOrDefaultDist
  split_ifs
  · exact labyrinthEntranceDist_nonneg hP i d
  · exact zero_le_one
  · exact le_rfl

theorem entranceOrDefaultDist_sum_eq_one [Fintype E] [Nonempty E]
    (P : Matrix (I ⊕ E) (I ⊕ E) ℝ) (i : I) :
    ∑ d : E, entranceOrDefaultDist P i d = 1 := by
  classical
  unfold entranceOrDefaultDist
  split_ifs with hpos
  · exact labyrinthEntranceDist_sum_eq_one hpos
  · simp

theorem chainPathLaw_isProbability_of_sum_eq_one [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {mu : I ⊕ E → ℝ}
    (hmu0 : ∀ a, 0 ≤ mu a) (hmu1 : ∑ a, mu a = 1) :
    IsProbabilityMeasure (chainPathLaw hP mu) := by
  have hinit : IsProbabilityMeasure (initialMeasure mu) := ⟨by
    simp only [initialMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype,
      smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hmu0 a), hmu1, ENNReal.ofReal_one]⟩
  rw [chainPathLaw_def]
  infer_instance

theorem excursionLawFrom_isProbability [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    [Nonempty E] {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) (i : I) :
    IsProbabilityMeasure (excursionLawFrom hP i) := by
  refine chainPathLaw_isProbability_of_sum_eq_one hP (fun a ↦ ?_) ?_
  · cases a with
    | inl _ => exact le_rfl
    | inr d => exact entranceOrDefaultDist_nonneg hP.1 i d
  · rw [Fintype.sum_sum_type]
    simp [entranceOrDefaultDist_sum_eq_one]

theorem stageStepMeasure_isProbability [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : ∀ a, 0 < pi a) (i : I) :
    IsProbabilityMeasure (stageStepMeasure hP pi i) where
  measure_univ := by
    rw [stageStepMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    have hterm : ∀ j : I,
        (ENNReal.ofReal (inducedVisibleMatrix P pi i j) •
          ((Measure.dirac i).prod ((Measure.dirac j).prod
            ((bernoulliMeasure (switchingProb P pi i j)).prod (excursionLawFrom hP i)))))
          Set.univ = ENNReal.ofReal (inducedVisibleMatrix P pi i j) := by
      intro j
      have := bernoulliMeasure_isProbability
        (switchingProb_nonneg hP.1 (fun a ↦ (hpi a).le) i j)
        (switchingProb_le_one hP.1 (fun a ↦ (hpi a).le) i j)
      have := excursionLawFrom_isProbability hP i
      simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun j _ ↦ inducedVisibleMatrix_nonneg hP.1 (fun a ↦ (hpi a).le) i j),
      inducedVisibleMatrix_rowSum_eq_one hP hpi i, ENNReal.ofReal_one]

theorem initStageMeasure_isProbability [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : ∀ a, 0 < pi a) :
    IsProbabilityMeasure (initStageMeasure hP pi) where
  measure_univ := by
    rw [initStageMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    have hterm : ∀ i : I,
        (ENNReal.ofReal (piHatI pi i) • stageStepMeasure hP pi i) Set.univ =
          ENNReal.ofReal (piHatI pi i) := by
      intro i
      have := stageStepMeasure_isProbability hP hpi i
      simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    simp_rw [hterm]
    have hpos := piHatI_isPositiveDist hpi
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hpos.1 i).le), hpos.2, ENNReal.ofReal_one]

theorem stageKernel_isMarkov [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : ∀ a, 0 < pi a) :
    IsMarkovKernel (stageKernel hP pi) := by
  have : IsMarkovKernel (Kernel.ofFunOfCountable (stageStepMeasure hP pi)) :=
    ⟨fun i ↦ stageStepMeasure_isProbability hP hpi i⟩
  rw [stageKernel]
  infer_instance

theorem initialExcursionLaw_isProbability [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    [Nonempty E] {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : ∀ a, 0 < pi a) :
    IsProbabilityMeasure (initialExcursionLaw hP pi) := by
  have hpos := piHatE_isPositiveDist hpi
  refine chainPathLaw_isProbability_of_sum_eq_one hP (fun a ↦ ?_) ?_
  · cases a with
    | inl _ => exact le_rfl
    | inr d => exact (hpos.1 d).le
  · rw [Fintype.sum_sum_type]
    simpa using hpos.2

/-- Joint probability measure on `ReconstructionSample I E` governing the independent initial
excursion $Z'$ and the renewal-stage Markov sequence $(Y_n, Y_{n+1}, G_n, Z^n)_{n \ge 0}$. -/
noncomputable def reconstructedSampleLaw [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : ∀ a, 0 < pi a) :
    Measure (ReconstructionSample I E) :=
  have := stageKernel_isMarkov hP hpi
  (initialExcursionLaw hP pi).prod
    (TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi))

theorem reconstructedSampleLaw_def [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : ∀ a, 0 < pi a) :
    reconstructedSampleLaw hP hpi =
      have := stageKernel_isMarkov hP hpi
      (initialExcursionLaw hP pi).prod
        (TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi)) := by
  rw [reconstructedSampleLaw]

/-- Induced path measure on `ℕ → I ⊕ E` of the spliced renewal-excursion process $W$. -/
noncomputable def reconstructedPathLaw [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : ∀ a, 0 < pi a) :
    Measure (ℕ → I ⊕ E) :=
  TauCeti.Probability.pathLaw (reconstructedSampleLaw hP hpi) reconstructedProcess

theorem reconstructedPathLaw_def [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : ∀ a, 0 < pi a) :
    reconstructedPathLaw hP hpi =
      TauCeti.Probability.pathLaw (reconstructedSampleLaw hP hpi) reconstructedProcess := by
  rw [reconstructedPathLaw]

theorem reconstructedSampleLaw_isProbability [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : ∀ a, 0 < pi a) :
    IsProbabilityMeasure (reconstructedSampleLaw hP hpi) := by
  have := initialExcursionLaw_isProbability hP hpi
  have := initStageMeasure_isProbability hP hpi
  have := stageKernel_isMarkov hP hpi
  rw [reconstructedSampleLaw]
  infer_instance

theorem measurable_firstHitI [Finite I] [Finite E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] :
    Measurable (firstHitI (I := I) (E := E)) := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite E
  have hleft : ∀ k : ℕ, MeasurableSet {z : ℕ → I ⊕ E | (z k).isLeft} := by
    intro k
    have hpre : ((fun z : ℕ → I ⊕ E ↦ (z k).isLeft) ⁻¹' {true}) = {z | (z k).isLeft} := by
      ext z; simp
    rw [← hpre]
    exact (measurableSet_singleton true).preimage
      ((measurable_of_countable Sum.isLeft).comp (measurable_pi_apply k))
  have hright : ∀ k : ℕ, MeasurableSet {z : ℕ → I ⊕ E | (z k).isRight} := by
    intro k
    have hpre : ((fun z : ℕ → I ⊕ E ↦ (z k).isRight) ⁻¹' {true}) = {z | (z k).isRight} := by
      ext z; simp
    rw [← hpre]
    exact (measurableSet_singleton true).preimage
      ((measurable_of_countable Sum.isRight).comp (measurable_pi_apply k))
  have hhits : MeasurableSet {z : ℕ → I ⊕ E | ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft} := by
    have heq : {z : ℕ → I ⊕ E | ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft} =
        ⋃ (k : ℕ) (_ : 1 ≤ k), {z | (z k).isLeft} := by
      ext z; simp
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hleft k
  have hfib : ∀ m : ℕ, MeasurableSet {z : ℕ → I ⊕ E | firstHitI z = m} := by
    intro m
    rcases m with _ | _ | m
    · have hemp : {z : ℕ → I ⊕ E | firstHitI z = 0} = ∅ := by
        ext z
        have := one_le_firstHitI z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        omega
      rw [hemp]
      exact MeasurableSet.empty
    · have heq1 : {z : ℕ → I ⊕ E | firstHitI z = 1} =
          {z | (z 1).isLeft} ∪ ({z | ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft})ᶜ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
        constructor
        · intro h1
          by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft
          · left
            unfold firstHitI at h1
            rw [dite_eq_left_of_eq_true (eq_true hex)] at h1
            rw [← h1]
            exact (Nat.find_spec hex).2
          · exact Or.inr hex
        · rintro (hl1 | hno)
          · exact firstHitI_eq_of_isLeft le_rfl (fun _ _ hlt ↦ by omega) hl1
          · unfold firstHitI
            exact dite_eq_right_of_eq_false (eq_false hno)
      rw [heq1]
      exact (hleft 1).union hhits.compl
    · have heq2 : {z : ℕ → I ⊕ E | firstHitI z = m + 2} =
          (⋂ j ∈ Finset.Ico 1 (m + 2), {z | (z j).isRight}) ∩ {z | (z (m + 2)).isLeft} := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ico]
        constructor
        · intro hm
          have hne : firstHitI z ≠ 1 := by omega
          have hl := isLeft_firstHitI_of_ne_one hne
          rw [hm] at hl
          exact ⟨fun j ⟨hj1, hjm⟩ ↦ isRight_of_lt_firstHitI hj1 (by omega), hl⟩
        · rintro ⟨hr, hl⟩
          exact firstHitI_eq_of_isLeft (by omega) (fun j hj1 hjm ↦ hr j ⟨hj1, hjm⟩) hl
      rw [heq2]
      exact (Finset.measurableSet_biInter _ fun j _ ↦ hright j).inter (hleft (m + 2))
  exact measurable_to_countable fun z ↦ hfib (firstHitI z)

theorem measurable_renewalTime [Finite I] [Finite E] [MeasurableSpace I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] (n : ℕ) :
    Measurable fun ω : ReconstructionSample I E ↦ renewalTime n ω.1 ω.2 := by
  induction n with
  | zero =>
    simp only [renewalTime]
    exact (measurable_firstHitI.comp measurable_fst).sub measurable_const
  | succ n ih =>
    simp only [renewalTime]
    have hm : Measurable fun ω : ReconstructionSample I E ↦ ω.2 n :=
      (measurable_pi_apply n).comp measurable_snd
    have hg : MeasurableSet {ω : ReconstructionSample I E | (ω.2 n).2.2.1 = true} := by
      have hpre : ((fun ω : ReconstructionSample I E ↦ (ω.2 n).2.2.1) ⁻¹' {true}) =
          {ω | (ω.2 n).2.2.1 = true} := rfl
      rw [← hpre]
      exact (measurableSet_singleton true).preimage
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hm)))
    have hz : Measurable fun ω : ReconstructionSample I E ↦ firstHitI (ω.2 n).2.2.2 :=
      measurable_firstHitI.comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hm)))
    exact Measurable.ite hg (ih.add measurable_const) ((ih.add hz).add measurable_const)

private noncomputable def stageEvalBounded (t k : ℕ) : ℕ → ReconstructionSample I E → I ⊕ E
  | 0, ω => (ω.2 k).2.2.2 (t - 1)
  | r + 1, ω =>
      if renewalTime k ω.1 ω.2 = r + 1 then (ω.2 k).2.2.2 (t - (r + 1) - 1)
      else stageEvalBounded t k r ω

private theorem stageEvalBounded_eq {t k r : ℕ} {ω : ReconstructionSample I E}
    (hle : renewalTime k ω.1 ω.2 ≤ r) :
    stageEvalBounded t k r ω = (ω.2 k).2.2.2 (t - renewalTime k ω.1 ω.2 - 1) := by
  induction r with
  | zero =>
    have h0 : renewalTime k ω.1 ω.2 = 0 := by omega
    simp [stageEvalBounded, h0]
  | succ r ih =>
    simp only [stageEvalBounded]
    by_cases heq : renewalTime k ω.1 ω.2 = r + 1
    · simp [heq]
    · simp [heq, ih (by omega)]

private theorem measurable_stageEvalBounded [Finite I] [Finite E] [MeasurableSpace I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] (t k r : ℕ) :
    Measurable (stageEvalBounded (I := I) (E := E) t k r) := by
  have hmk : Measurable fun ω : ReconstructionSample I E ↦ ω.2 k :=
    (measurable_pi_apply k).comp measurable_snd
  have htraj : Measurable fun ω : ReconstructionSample I E ↦ (ω.2 k).2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hmk))
  have hrt : Measurable fun ω : ReconstructionSample I E ↦ renewalTime k ω.1 ω.2 :=
    measurable_renewalTime k
  induction r with
  | zero =>
    simp only [stageEvalBounded]
    exact (measurable_pi_apply (t - 1)).comp htraj
  | succ r ih =>
    simp only [stageEvalBounded]
    exact Measurable.ite (measurableSet_eq_fun hrt measurable_const)
      ((measurable_pi_apply (t - (r + 1) - 1)).comp htraj) ih

private noncomputable def tailEval (t : ℕ) : ℕ → ReconstructionSample I E → I ⊕ E
  | 0, ω =>
      if t = renewalTime 0 ω.1 ω.2 then .inl (ω.2 0).1
      else stageEvalBounded t 0 t ω
  | k + 1, ω =>
      if t < renewalTime (k + 1) ω.1 ω.2 then tailEval t k ω
      else if t = renewalTime (k + 1) ω.1 ω.2 then .inl (ω.2 (k + 1)).1
      else stageEvalBounded t (k + 1) t ω

private theorem measurable_tailEval [Finite I] [Finite E] [MeasurableSpace I]
    [MeasurableSingletonClass I] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] (t k : ℕ) :
    Measurable (tailEval (I := I) (E := E) t k) := by
  have := Fintype.ofFinite I
  have := Fintype.ofFinite E
  induction k with
  | zero =>
    simp only [tailEval]
    have heq : MeasurableSet {ω : ReconstructionSample I E | t = renewalTime 0 ω.1 ω.2} :=
      measurableSet_eq_fun measurable_const (measurable_renewalTime 0)
    have hm0 : Measurable fun ω : ReconstructionSample I E ↦ ω.2 0 :=
      (measurable_pi_apply 0).comp measurable_snd
    have hleft : Measurable fun ω : ReconstructionSample I E ↦
        (Sum.inl (ω.2 0).1 : I ⊕ E) :=
      (measurable_of_countable (Sum.inl : I → I ⊕ E)).comp (measurable_fst.comp hm0)
    exact Measurable.ite heq hleft (measurable_stageEvalBounded t 0 t)
  | succ k ih =>
    simp only [tailEval]
    have hlt : MeasurableSet {ω : ReconstructionSample I E | t < renewalTime (k + 1) ω.1 ω.2} :=
      measurableSet_lt measurable_const (measurable_renewalTime (k + 1))
    have heq : MeasurableSet {ω : ReconstructionSample I E | t = renewalTime (k + 1) ω.1 ω.2} :=
      measurableSet_eq_fun measurable_const (measurable_renewalTime (k + 1))
    have hmk : Measurable fun ω : ReconstructionSample I E ↦ ω.2 (k + 1) :=
      (measurable_pi_apply (k + 1)).comp measurable_snd
    have hleft : Measurable fun ω : ReconstructionSample I E ↦
        (Sum.inl (ω.2 (k + 1)).1 : I ⊕ E) :=
      (measurable_of_countable (Sum.inl : I → I ⊕ E)).comp (measurable_fst.comp hmk)
    exact Measurable.ite hlt ih (Measurable.ite heq hleft (measurable_stageEvalBounded t (k + 1) t))

theorem measurable_reconstructedProcess [Finite I] [Finite E] [MeasurableSpace I]
    [MeasurableSingletonClass I] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] (t : ℕ) :
    Measurable (reconstructedProcess (I := I) (E := E) t) := by
  classical
  have h0 : MeasurableSet {ω : ReconstructionSample I E | t < renewalTime 0 ω.1 ω.2} :=
    measurableSet_lt measurable_const (measurable_renewalTime 0)
  have h1 : Measurable fun ω : ReconstructionSample I E ↦ ω.1 (t + 1) :=
    (measurable_pi_apply (t + 1)).comp measurable_fst
  have htail_eq : ∀ (k : ℕ) (ω : ReconstructionSample I E),
      renewalTime 0 ω.1 ω.2 ≤ t → t < renewalTime (k + 1) ω.1 ω.2 →
      tailEval t k ω = reconstructedProcess t ω := by
    intro k ω h0le hklt
    induction k with
    | zero =>
      simp only [tailEval]
      by_cases heqt : t = renewalTime 0 ω.1 ω.2
      · simp [heqt, reconstructedProcess_renewalTime]
      · simp [heqt, stageEvalBounded_eq h0le,
          reconstructedProcess_between_renewalTime (lt_of_le_of_ne h0le (Ne.symm heqt)) hklt]
    | succ k ih =>
      simp only [tailEval]
      by_cases hlt1 : t < renewalTime (k + 1) ω.1 ω.2
      · simp [hlt1, ih hlt1]
      · simp only [hlt1, ↓reduceIte]
        have hk1le : renewalTime (k + 1) ω.1 ω.2 ≤ t := not_lt.mp hlt1
        by_cases heqt : t = renewalTime (k + 1) ω.1 ω.2
        · simp [heqt, reconstructedProcess_renewalTime]
        · simp [heqt, stageEvalBounded_eq hk1le,
            reconstructedProcess_between_renewalTime (lt_of_le_of_ne hk1le (Ne.symm heqt)) hklt]
  have hcomp : reconstructedProcess (I := I) (E := E) t = fun ω : ReconstructionSample I E ↦
      if t < renewalTime 0 ω.1 ω.2 then ω.1 (t + 1) else tailEval t t ω := by
    funext ω
    by_cases ht : t < renewalTime 0 ω.1 ω.2
    · simp [ht, reconstructedProcess_lt_renewalTime_zero ht]
    · simp only [ht, ↓reduceIte]
      have hle := le_renewalTime (t + 1) ω.1 ω.2
      exact (htail_eq t ω (not_lt.mp ht) (by omega)).symm
  rw [hcomp]
  exact Measurable.ite h0 h1 (measurable_tailEval t t)

end RenewalExcursionProcess

end Theorem4_1

end Papers.arxiv_2402_14019
