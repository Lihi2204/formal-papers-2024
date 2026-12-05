module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Itoh, "Narayana numbers in
   "explicit sufficient invariants for an interacting particle system ( by Itoh, Mallows, and
   Shepp)"", arXiv:2412.14777 (v1), https://arxiv.org/abs/2412.14777v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14777.GeneratingFunction
public import Papers.arxiv_2412_14777.GraphSDEMartingale
public import Papers.arxiv_2412_14777.PlaneTrees
public import Papers.arxiv_2412_14777.SDEHittingHelpers
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import Mathlib.Probability.Martingale.OptionalStopping
import Papers.arxiv_2412_14777.WrightFisherWitness

/-!
# End-to-End Star Graph $S_2$ Law, Continuous-Time Optional Stopping, and Plane-Tree Bridge

Connects the weak graph-diffusion SDE formalization (`GraphSDE.lean`, `GraphSDEMartingale.lean`),
the Shannon-entropy hitting-time bounds (`SDEHittingHelpers.lean`), the combinatorial enumeration of
plane unlabeled trees (`PlaneTrees.lean`), and the generating-function fundamental equation
(`GeneratingFunction.lean`) for Yoshiaki Itoh, *"Narayana numbers in 'explicit sufficient
invariants for an interacting particle system (by Itoh, Mallows, and Shepp)'"*
(`arXiv:2412.14777v1`), on an arbitrary filtered probability space $(\Omega, m_\Omega, \mathcal{F},
P)$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_14777.aestronglyMeasurable_stoppedValue_of_continuous`,
  `Papers.arxiv_2412_14777.integral_stoppedValue_eq_integral_zero_of_bdd_continuous`,
  `Papers.arxiv_2412_14777.integral_stoppedValue_eq_integral_zero_of_bdd_continuous_ae`:
  continuous-time Optional Stopping Theorem for uniformly bounded, (a.e.) sample-path-continuous
  `ℝ≥0`-indexed martingales at an a.s. finite stopping time $\tau : \Omega \to \mathrm{WithTop}\
  \mathbb{R}_{\ge 0}$ ($P(\tau < \infty) = 1$, `main.tex`, line 103).
* `Papers.arxiv_2412_14777.IsGraphDiffusionSolution.martingale_narayanaInvariantProcess`:
  for any weak solution $X$ to the $S_2$ graph diffusion SDE (`main.tex`, Eq. (2)) on
  $(\Omega, m_\Omega, \mathcal{F}, P)$ and $|u| < 1/4$, $Z_u(t) = \sum_{n \ge 2} \frac{u^n}{n}
  Y_n(X(t))$ is an a.s. uniformly bounded `MeasureTheory.Martingale` (`main.tex`, line 175).
* `Papers.arxiv_2412_14777.isClosed_isGraphDeathState`,
  `Papers.arxiv_2412_14777.IsGraphDiffusionSolution.hittingTime_deathState`,
  `IsGraphDiffusionSolution.isStoppingTime_hittingTime_deathState_of_continuous`:
  closedness of death states and proof of `main.tex`, lines 100–103: for any weak solution $X$ on
  $S_2$, the first death-state hitting time $\tau$ is a null-augmented stopping time agreeing a.e.
  with an `(ℱ.ambientNullAugmentation P)`-stopping time (and an `ℱ`-stopping time when paths are
  everywhere continuous), satisfies $P(\tau < \infty) = 1$, $\mathbb{E}[\tau] \le 2 \log 2$, and
  hits a normalized death state almost surely.
* `Papers.arxiv_2412_14777.IsGraphDiffusionSolution.integral_eval_narayanaMartingalePoly_stopped`,
  `Papers.arxiv_2412_14777.IsGraphDiffusionSolution.fundamental_equation_deathState_law`:
  end-to-end derivation of $E[Y_n(X(\tau))] = Y_n(X(0))$ (`main.tex`, line 159) and the
  **fundamental equation** $E[Z_u(\tau)] = Z_u(0)$ (`main.tex`, Eq. (6)–(8)) at the first
  death-state hitting time $\tau$.
* `Papers.arxiv_2412_14777.inv_smul_narayanaMartingalePoly_eq_sum_planeTreeCount`:
  direct combinatorial bridge expressing $\frac{1}{n} Y_n(X)$ via `planeTreeCount n i`.
* `Papers.arxiv_2412_14777.isNormalizedGraphDeathState_starGraphS2_iff`,
  `Papers.arxiv_2412_14777.IsGraphDiffusionSolution.const_of_isNormalizedGraphDeathState`,
  `Papers.arxiv_2412_14777.nonvacuous_graphDiffusionSolution_fundamental_equation`:
  absorption characterization on $S_2$, stationary death-state solutions, and an interior non-death
  diffusing Wright–Fisher witness (`x₀ = ![1 / 2, 1 / 2, 0]`) for the fundamental equation.
-/

public section

namespace Papers.arxiv_2412_14777

open Finset Filter MeasureTheory MvPolynomial ProbabilityTheory SimpleGraph TauCeti
  TauCeti.Probability
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### Continuous-time Optional Stopping for bounded continuous martingales -/

section ContinuousOptionalStopping

private def dyadicGrid (k m : ℕ) : ℝ≥0 :=
  (m : ℝ≥0) / (2 : ℝ≥0) ^ k

private lemma dyadicGrid_mono (k : ℕ) : Monotone (dyadicGrid k) := fun _ _ hab ↦
  div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity)

private lemma dyadicGrid_zero (k : ℕ) : dyadicGrid k 0 = 0 := by simp [dyadicGrid]

private def dyadicFiltration {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 m0) (k : ℕ) : Filtration ℕ m0 where
  seq m := ℱ (dyadicGrid k m)
  mono' _ _ hmn := ℱ.mono (dyadicGrid_mono k hmn)
  le' m := ℱ.le (dyadicGrid k m)

private def dyadicCeilTruncNat {Ω : Type*} (k : ℕ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℕ :=
  match τ ω with
  | ⊤ => 2 ^ k * k
  | (t : ℝ≥0) => min (Nat.ceil ((2 : ℝ) ^ k * (t : ℝ))) (2 ^ k * k)

private def dyadicCeilTrunc {Ω : Type*} (k : ℕ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℕ :=
  (dyadicCeilTruncNat k τ ω : ℕ)

private lemma dyadicCeilTruncNat_le {Ω : Type*} (k : ℕ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    dyadicCeilTruncNat k τ ω ≤ 2 ^ k * k := by
  unfold dyadicCeilTruncNat
  cases τ ω with
  | top => exact le_rfl
  | coe t => exact min_le_right _ _

private lemma dyadicCeilTrunc_le {Ω : Type*} (k : ℕ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    dyadicCeilTrunc k τ ω ≤ (2 ^ k * k : ℕ) :=
  WithTop.coe_le_coe.mpr (dyadicCeilTruncNat_le k τ ω)

private lemma isStoppingTime_dyadicCeilTrunc {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 m0} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (k : ℕ) :
    IsStoppingTime (dyadicFiltration ℱ k) (dyadicCeilTrunc k τ) := by
  intro m
  have hset : {ω | dyadicCeilTrunc k τ ω ≤ m} =
      if 2 ^ k * k ≤ m then Set.univ else {ω | τ ω ≤ dyadicGrid k m} := by
    ext ω
    change dyadicCeilTrunc k τ ω ≤ (m : WithTop ℕ) ↔ _
    split_ifs with hm
    · simp only [Set.mem_univ, iff_true]
      exact (dyadicCeilTrunc_le k τ ω).trans (WithTop.coe_le_coe.mpr hm)
    · change (dyadicCeilTruncNat k τ ω : WithTop ℕ) ≤ (m : WithTop ℕ) ↔
        τ ω ≤ (dyadicGrid k m : WithTop ℝ≥0)
      rw [Nat.cast_le]
      unfold dyadicCeilTruncNat
      cases τ ω with
      | top => simp only [hm, false_iff, top_le_iff]; exact WithTop.coe_ne_top
      | coe t =>
        rw [WithTop.coe_le_coe, min_le_iff]
        simp only [hm, or_false, Nat.ceil_le]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hgrid : (dyadicGrid k m : ℝ) = (m : ℝ) / (2 : ℝ) ^ k := by simp [dyadicGrid]
        rw [← NNReal.coe_le_coe, hgrid, le_div_iff₀ h2pos, mul_comm]
  change MeasurableSet[ℱ (dyadicGrid k m)] {ω | dyadicCeilTrunc k τ ω ≤ m}
  rw [hset]
  split_ifs
  · exact MeasurableSet.univ
  · exact hτ (dyadicGrid k m)

private lemma stoppedValue_dyadicCeilTrunc {Ω E : Type*} (M : ℝ≥0 → Ω → E) (k : ℕ)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    stoppedValue (fun m ↦ M (dyadicGrid k m)) (dyadicCeilTrunc k τ) ω =
      M (dyadicGrid k (dyadicCeilTruncNat k τ ω)) ω :=
  rfl

private lemma tendsto_dyadicGrid_ceilTrunc {Ω : Type*} {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    {t : ℝ≥0} (ht : τ ω = t) :
    Tendsto (fun k : ℕ ↦ dyadicGrid k (dyadicCeilTruncNat k τ ω)) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  have hult : (fun k : ℕ ↦ (dyadicGrid k (dyadicCeilTruncNat k τ ω) : ℝ)) =ᶠ[atTop]
      fun k : ℕ ↦ (Nat.ceil ((2 : ℝ) ^ k * (t : ℝ)) : ℝ) / (2 : ℝ) ^ k := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (t : ℝ))] with k hk
    have hle : Nat.ceil ((2 : ℝ) ^ k * (t : ℝ)) ≤ 2 ^ k * k := by
      rw [Nat.ceil_le]
      have htk : (t : ℝ) ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
      calc (2 : ℝ) ^ k * (t : ℝ) ≤ (2 : ℝ) ^ k * (k : ℝ) := by gcongr
        _ = ((2 ^ k * k : ℕ) : ℝ) := by push_cast; ring
    simp [dyadicGrid, dyadicCeilTruncNat, ht, min_eq_left hle]
  refine Tendsto.congr' hult.symm ?_
  have hinv : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using (tendsto_const_nhds (x := (t : ℝ))).add hinv)
    (fun k ↦ by rw [le_div_iff₀ (by positivity), mul_comm]; exact Nat.le_ceil _) (fun k ↦ ?_)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  calc (Nat.ceil ((2 : ℝ) ^ k * (t : ℝ)) : ℝ) / (2 : ℝ) ^ k
      ≤ ((2 : ℝ) ^ k * (t : ℝ) + 1) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le h2pos.le
    _ = (t : ℝ) + ((2 : ℝ) ^ k)⁻¹ := by field_simp [h2pos.ne']

private lemma martingale_dyadic {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m0} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (k : ℕ) :
    Martingale (fun m ↦ M (dyadicGrid k m)) (dyadicFiltration ℱ k) P :=
  ⟨fun m ↦ hM.stronglyAdapted (dyadicGrid k m),
    fun _ _ hmn ↦ hM.condExp_ae_eq (dyadicGrid_mono k hmn)⟩

private lemma martingale_expected_stoppedValue_eq_zero {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ P) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    {N : ℕ} (hbdd : ∀ ω, τ ω ≤ N) :
    (∫ ω, stoppedValue M τ ω ∂P) = ∫ ω, M 0 ω ∂P := by
  have h1 := hM.submartingale.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) hτ
    (fun x ↦ show (0 : WithTop ℕ) ≤ τ x from zero_le) hbdd
  have h2 := hM.neg.submartingale.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) hτ
    (fun x ↦ show (0 : WithTop ℕ) ≤ τ x from zero_le) hbdd
  simp only [stoppedValue_const] at h1 h2
  have h2' : -(∫ ω, M 0 ω ∂P) ≤ -(∫ ω, stoppedValue M τ ω ∂P) := by
    simpa only [← integral_neg, stoppedValue, Pi.neg_apply] using h2
  linarith

private lemma tendsto_dyadicApprox_stoppedValue {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} (M : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ ω, Continuous (fun t ↦ M t ω)) {τ : Ω → WithTop ℝ≥0} (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ M (dyadicGrid k (dyadicCeilTruncNat k τ ω)) ω) atTop
      (𝓝 (stoppedValue M τ ω)) := by
  filter_upwards [hfin] with ω hω
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hω
  have hstop : stoppedValue M τ ω = M t ω := by simp only [stoppedValue, ← ht]; rfl
  rw [hstop]
  exact (hcont ω).continuousAt.tendsto.comp (tendsto_dyadicGrid_ceilTrunc ht.symm)

/-- Sample-path continuity and adaptedness imply a.e.-strong measurability of the stopped value
`stoppedValue M τ` at any a.s. finite stopping time $\tau : \Omega \to \mathrm{WithTop}\
\mathbb{R}_{\ge 0}$. -/
theorem aestronglyMeasurable_stoppedValue_of_continuous {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 m0} {M : ℝ≥0 → Ω → ℝ}
    (hadp : StronglyAdapted ℱ M) (hcont : ∀ ω, Continuous (fun t ↦ M t ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    AEStronglyMeasurable (stoppedValue M τ) P := by
  let F : ℕ → Ω → ℝ := fun k ω ↦ M (dyadicGrid k (dyadicCeilTruncNat k τ ω)) ω
  have hmeas_k : ∀ k : ℕ, AEStronglyMeasurable (F k) P := fun k ↦ by
    have hst := isStoppingTime_dyadicCeilTrunc hτ k
    have hsum_eq : F k = fun ω ↦ ∑ j ∈ Finset.range (2 ^ k * k + 1),
        ({ω | dyadicCeilTrunc k τ ω = (j : WithTop ℕ)}).indicator
          (M (dyadicGrid k j)) ω := by
      funext ω
      rw [Finset.sum_eq_single (dyadicCeilTruncNat k τ ω)]
      · simp [F, dyadicCeilTrunc]
      · intro j _ hjne
        refine Set.indicator_of_notMem ?_ _
        change ¬((dyadicCeilTruncNat k τ ω : WithTop ℕ) = (j : WithTop ℕ))
        rw [Nat.cast_inj]; exact Ne.symm hjne
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr
          (Nat.lt_succ_of_le (dyadicCeilTruncNat_le k τ ω))))
    rw [hsum_eq]
    refine (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ ?_).aestronglyMeasurable
    exact ((hadp (dyadicGrid k j)).mono (ℱ.le _)).indicator
      ((dyadicFiltration ℱ k).le j _ (hst.measurableSet_eq j))
  exact aestronglyMeasurable_of_tendsto_ae atTop hmeas_k
    (tendsto_dyadicApprox_stoppedValue M hcont hfin)

private lemma martingale_ambientNullAugmentation {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m0} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) :
    Martingale M (ℱ.ambientNullAugmentation P) P := by
  let 𝒢 := ℱ.ambientNullAugmentation P
  have hadp : StronglyAdapted 𝒢 M := fun t ↦
    (hM.stronglyAdapted t).mono (ℱ.le_ambientNullAugmentation P t)
  have hset : ∀ t₁ t₂ : ℝ≥0, t₁ ≤ t₂ → ∀ s : Set Ω, MeasurableSet[𝒢 t₁] s →
      ∫ ω in s, M t₁ ω ∂P = ∫ ω in s, M t₂ ω ∂P := by
    intro t₁ t₂ hle s hs
    obtain ⟨_, t, ht_meas, hst⟩ := (ℱ.measurableSet_ambientNullAugmentation_iff P t₁ s).mp hs
    rw [setIntegral_congr_set hst, setIntegral_congr_set hst]
    exact hM.setIntegral_eq hle ht_meas
  have hsub : Submartingale M 𝒢 P :=
    submartingale_of_setIntegral_le hadp hM.integrable fun t₁ t₂ hle s hs ↦
      (hset t₁ t₂ hle s hs).le
  have hsub_neg : Submartingale (-M) 𝒢 P :=
    submartingale_of_setIntegral_le hadp.neg (fun t ↦ (hM.integrable t).neg)
      fun t₁ t₂ hle s hs ↦ by
        simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff, (hset t₁ t₂ hle s hs).ge]
  exact martingale_iff.mpr ⟨by simpa only [neg_neg] using hsub_neg.neg, hsub⟩

private lemma aestronglyMeasurable_stoppedValue_of_continuous_ae {Ω : Type*}
    {m0 : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 m0} {M : ℝ≥0 → Ω → ℝ}
    (hadp : StronglyAdapted ℱ M) (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (ℱ.ambientNullAugmentation P) τ)
    (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    AEStronglyMeasurable (stoppedValue M τ) P := by
  classical
  let 𝒢 := ℱ.ambientNullAugmentation P
  obtain ⟨N, hEN, hN_meas, hN_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hcont : P {ω | ¬ Continuous (fun t ↦ M t ω)} = 0)
  have hNc : ∀ᵐ ω ∂P, ω ∉ N := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hN_null
  let M' : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N then 0 else M t ω
  have hadp' : StronglyAdapted 𝒢 M' := fun t ↦
    stronglyMeasurable_const.ite
      (ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null)
      ((hadp t).mono (ℱ.le_ambientNullAugmentation P t))
  have hcont' : ∀ ω, Continuous (fun t ↦ M' t ω) := fun ω ↦ by
    by_cases hω : ω ∈ N
    · simpa [M', hω] using continuous_const
    · simpa [M', hω] using (by by_contra hbad; exact hω (hEN hbad) : Continuous (fun t ↦ M t ω))
  refine (aestronglyMeasurable_stoppedValue_of_continuous hadp' hcont' hτ hfin).congr
    (hNc.mono fun ω hω ↦ ?_)
  dsimp only [stoppedValue, M']; exact ite_eq_right_iff.mpr fun h ↦ (hω h).elim

/-- **Continuous-time Optional Stopping Theorem for bounded continuous martingales**:
if $M : \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}$ is a uniformly bounded, sample-path-continuous
`MeasureTheory.Martingale` on a probability space $(\Omega, P)$ and $\tau : \Omega \to
\mathrm{WithTop}\ \mathbb{R}_{\ge 0}$ is an a.s. finite stopping time ($P(\tau < \infty) = 1$),
then $\mathbb{E}[M_\tau] = \mathbb{E}[M_0]$. -/
theorem integral_stoppedValue_eq_integral_zero_of_bdd_continuous {Ω : Type*}
    {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m0} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hcont : ∀ ω, Continuous (fun t ↦ M t ω))
    {C : ℝ} (hbdd : ∀ t ω, |M t ω| ≤ C)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    (∫ ω, stoppedValue M τ ω ∂P) = ∫ ω, M 0 ω ∂P := by
  let F : ℕ → Ω → ℝ := fun k ω ↦ M (dyadicGrid k (dyadicCeilTruncNat k τ ω)) ω
  have hmeas_k : ∀ k : ℕ, AEStronglyMeasurable (F k) P := fun k ↦
    ((martingale_dyadic hM k).submartingale.integrable_stoppedValue
      (isStoppingTime_dyadicCeilTrunc hτ k) (dyadicCeilTrunc_le k τ)).aestronglyMeasurable.congr
      (Eventually.of_forall fun ω ↦ stoppedValue_dyadicCeilTrunc M k τ ω)
  have heq_k : ∀ k : ℕ, (∫ ω, F k ω ∂P) = ∫ ω, M 0 ω ∂P := fun k ↦ by
    simpa only [F, stoppedValue_dyadicCeilTrunc, dyadicGrid_zero] using
      martingale_expected_stoppedValue_eq_zero (martingale_dyadic hM k)
        (isStoppingTime_dyadicCeilTrunc hτ k) (dyadicCeilTrunc_le k τ)
  have htend_int : Tendsto (fun k : ℕ ↦ ∫ ω, F k ω ∂P) atTop (𝓝 (∫ ω, stoppedValue M τ ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C) hmeas_k (integrable_const C)
      (fun k ↦ Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hbdd _ ω)
      (tendsto_dyadicApprox_stoppedValue M hcont hfin)
  have htend_const : Tendsto (fun k : ℕ ↦ ∫ ω, F k ω ∂P) atTop (𝓝 (∫ ω, M 0 ω ∂P)) := by
    simp_rw [heq_k]; exact tendsto_const_nhds
  exact tendsto_nhds_unique htend_int htend_const

/-- **Continuous-time Optional Stopping Theorem for a.e.-continuous, a.e.-bounded martingales**:
if $M : \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}$ is an a.e. sample-path-continuous, a.e.
uniformly bounded `MeasureTheory.Martingale` on $(\Omega, \mathcal{F}, P)$ and $\tau : \Omega \to
\mathrm{WithTop}\ \mathbb{R}_{\ge 0}$ is an a.s. finite stopping time with respect to
`ℱ.ambientNullAugmentation P`, then $\mathbb{E}[M_\tau] = \mathbb{E}[M_0]$. -/
theorem integral_stoppedValue_eq_integral_zero_of_bdd_continuous_ae {Ω : Type*}
    {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m0} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    {C : ℝ} (hbdd : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ C)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (ℱ.ambientNullAugmentation P) τ)
    (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    (∫ ω, stoppedValue M τ ω ∂P) = ∫ ω, M 0 ω ∂P := by
  classical
  let 𝒢 := ℱ.ambientNullAugmentation P
  have hC_nn : 0 ≤ C := by obtain ⟨ω₀, hω₀⟩ := hbdd.exists; exact (abs_nonneg _).trans (hω₀ 0)
  let E : Set Ω := {ω | ¬ (Continuous (fun t ↦ M t ω) ∧ ∀ t, |M t ω| ≤ C)}
  obtain ⟨N, hEN, hN_meas, hN_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp (hcont.and hbdd) : P E = 0)
  have hNc : ∀ᵐ ω ∂P, ω ∉ N := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hN_null
  let M' : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N then 0 else M t ω
  have hadp' : StronglyAdapted 𝒢 M' := fun t ↦
    stronglyMeasurable_const.ite
      (ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null)
      ((hM.stronglyAdapted t).mono (ℱ.le_ambientNullAugmentation P t))
  have hM'_mart : Martingale M' 𝒢 P :=
    (martingale_ambientNullAugmentation hM).congr hadp' fun t ↦ hNc.mono fun ω hω ↦
      (ite_eq_right_iff.mpr fun h ↦ (hω h).elim).symm
  have hok_of : ∀ ω, ω ∉ N → Continuous (fun t ↦ M t ω) ∧ ∀ t, |M t ω| ≤ C := fun ω hω ↦ by
    by_contra hbad; exact hω (hEN hbad)
  have hcont' : ∀ ω, Continuous (fun t ↦ M' t ω) := fun ω ↦ by
    by_cases hω : ω ∈ N
    · simpa [M', hω] using continuous_const
    · simpa [M', hω] using (hok_of ω hω).1
  have hbdd' : ∀ t ω, |M' t ω| ≤ C := fun t ω ↦ by
    by_cases hω : ω ∈ N
    · simp [M', hω, hC_nn]
    · simpa [M', hω] using (hok_of ω hω).2 t
  have host := integral_stoppedValue_eq_integral_zero_of_bdd_continuous
    hM'_mart hcont' hbdd' hτ hfin
  have hstop_eq : stoppedValue M' τ =ᵐ[P] stoppedValue M τ := hNc.mono fun ω hω ↦ by
    dsimp only [stoppedValue, M']; exact ite_eq_right_iff.mpr fun h ↦ (hω h).elim
  have h0_eq : M' 0 =ᵐ[P] M 0 :=
    hNc.mono fun ω hω ↦ ite_eq_right_iff.mpr fun h ↦ (hω h).elim
  rw [← integral_congr_ae hstop_eq, host, integral_congr_ae h0_eq]

end ContinuousOptionalStopping

/-! ### End-to-end $S_2$ martingale invariants, hitting time, and fundamental equation -/

section StarGraphEndToEnd

private lemma continuous_sum_finset {α β : Type*} [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset α) {f : α → ℝ≥0 → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma stronglyMeasurable_tsum {Ω : Type*} {m : MeasurableSpace Ω}
    {f : ℕ → Ω → ℝ} (hf : ∀ n : ℕ, StronglyMeasurable[m] (f n)) :
    StronglyMeasurable[m] (fun ω ↦ ∑' n : ℕ, f n ω) := by
  let S : Set Ω := ⋃ M : ℕ, ⋂ N : ℕ, {ω | ∑ i ∈ Finset.range N, |f i ω| ≤ (M : ℝ)}
  have hS_meas : MeasurableSet[m] S := by
    refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun N ↦ ?_
    exact (Finset.stronglyMeasurable_fun_sum (Finset.range N) fun i _ ↦
      continuous_abs.comp_stronglyMeasurable (hf i)).measurable measurableSet_Iic
  have hS_iff : ∀ ω : Ω, ω ∈ S ↔ Summable (fun n ↦ f n ω) := by
    intro ω
    simp only [S, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [← summable_abs_iff]
    refine ⟨fun ⟨M, hM⟩ ↦ summable_of_sum_range_le (fun _ ↦ abs_nonneg _) hM, fun hsum ↦ ?_⟩
    obtain ⟨M, hM⟩ := exists_nat_ge (∑' n : ℕ, |f n ω|)
    exact ⟨M, fun N ↦
      (sum_le_hasSum (Finset.range N) (fun _ _ ↦ abs_nonneg _) hsum.hasSum).trans hM⟩
  have heq : (fun ω ↦ ∑' n : ℕ, f n ω) =
      S.indicator (fun ω ↦ limUnder atTop (fun N : ℕ ↦ ∑ i ∈ Finset.range N, f i ω)) := by
    ext ω
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      exact ((hS_iff ω).mp hω).hasSum.tendsto_sum_nat.limUnder_eq.symm
    · rw [Set.indicator_of_notMem hω, tsum_eq_zero_of_not_summable (mt (hS_iff ω).mpr hω)]
  rw [heq]
  exact (StronglyMeasurable.limUnder fun N ↦
    Finset.stronglyMeasurable_fun_sum (Finset.range N) fun i _ ↦ hf i).indicator hS_meas

/-- **Generating function $Z_u(t)$ of an $S_2$ graph diffusion solution is a bounded martingale**
(`main.tex`, Eq. (5), line 175): directly combines `GraphSDEMartingale.lean`
(`IsGraphDiffusionSolution.martingale_narayanaMartingalePoly`) with `GeneratingFunction.lean`
(`martingale_narayanaInvariantProcess`). -/
theorem IsGraphDiffusionSolution.martingale_narayanaInvariantProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : starGraphS2.edgeFinset → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → Fin 3 → ℝ} {x₀ : Fin 3 → ℝ}
    (hX : IsGraphDiffusionSolution starGraphS2 ℱ P B X x₀) {u : ℝ} (hu : |u| < 1 / 4) :
    Martingale (narayanaInvariantProcess u X) ℱ P ∧
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |narayanaInvariantProcess u X t ω| ≤
      (1 - Real.sqrt (1 - 2 * |u|)) / 2 - |u| / 2 := by
  classical
  have := hX.isProbabilityMeasure
  let good : ℝ≥0 → Ω → Prop := fun t ω ↦
    0 ≤ X t ω 0 ∧ 0 ≤ X t ω 1 ∧ 0 ≤ X t ω 2 ∧ X t ω 0 + X t ω 1 + X t ω 2 = 1
  let X' : ℝ≥0 → Ω → Fin 3 → ℝ := fun t ω ↦ if good t ω then X t ω else ![1, 0, 0]
  have hgood_meas (t : ℝ≥0) : MeasurableSet[ℱ t] {ω | good t ω} :=
    ((hX.stronglyAdapted 0 t).measurable measurableSet_Ici).inter
      (((hX.stronglyAdapted 1 t).measurable measurableSet_Ici).inter
        (((hX.stronglyAdapted 2 t).measurable measurableSet_Ici).inter
          ((((hX.stronglyAdapted 0 t).measurable.add
            (hX.stronglyAdapted 1 t).measurable).add
            (hX.stronglyAdapted 2 t).measurable) (measurableSet_singleton 1))))
  have hgood_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, good t ω := by
    filter_upwards [hX.ae_nonneg, hX.ae_sum_eq_one] with ω hnn hsum t
    have hs := hsum t; rw [Fin.sum_univ_three] at hs
    exact ⟨hnn t 0, hnn t 1, hnn t 2, hs⟩
  have hX'_bdd : ∀ t ω, |X' t ω 1| + |X' t ω 2| ≤ 1 := fun t ω ↦ by
    by_cases hg : good t ω
    · simp only [X', hg, ↓reduceIte]
      rw [abs_of_nonneg hg.2.1, abs_of_nonneg hg.2.2.1]; linarith [hg.1, hg.2.2.2]
    · simp [X', hg]
  have hX'_mart : ∀ m : ℕ,
      Martingale (fun t ω ↦ MvPolynomial.eval (X' t ω) (narayanaMartingalePoly (m + 2))) ℱ P := by
    intro m
    refine (hX.martingale_narayanaMartingalePoly (m + 2)).congr (fun t ↦ ?_) fun t ↦ ?_
    · have heq : (fun ω ↦ MvPolynomial.eval (X' t ω) (narayanaMartingalePoly (m + 2))) =
          fun ω ↦ if ω ∈ {ω | good t ω} then
            MvPolynomial.eval (X t ω) (narayanaMartingalePoly (m + 2))
          else MvPolynomial.eval (![1, 0, 0] : Fin 3 → ℝ) (narayanaMartingalePoly (m + 2)) := by
        ext ω; by_cases hg : good t ω <;> simp [X', hg]
      rw [heq]
      exact ((hX.martingale_narayanaMartingalePoly (m + 2)).stronglyAdapted t).ite
        (hgood_meas t) stronglyMeasurable_const
    · filter_upwards [hgood_ae] with ω hω; simp [X', hω t]
  have hZ'_mart :=
    (_root_.Papers.arxiv_2412_14777.martingale_narayanaInvariantProcess
      ℱ hu X' hX'_bdd hX'_mart).1
  have hZ_sa : StronglyAdapted ℱ (narayanaInvariantProcess u X) := fun t ↦ by
    rw [show narayanaInvariantProcess u X t = fun ω ↦ ∑' m : ℕ, narayanaInvariantTerm u m (X t ω)
      from by ext ω; rw [narayanaInvariantProcess_def, narayanaInvariantGenFun_def]]
    refine stronglyMeasurable_tsum fun m ↦ ?_
    rw [show (fun ω ↦ narayanaInvariantTerm u m (X t ω)) = fun ω ↦
        (u ^ (m + 2) / ((m + 2 : ℕ) : ℝ)) *
          MvPolynomial.eval (X t ω) (narayanaMartingalePoly (m + 2)) from by
      ext ω; exact narayanaInvariantTerm_def u m (X t ω)]
    exact stronglyMeasurable_const.mul
      ((hX.martingale_narayanaMartingalePoly (m + 2)).stronglyAdapted t)
  refine ⟨hZ'_mart.congr hZ_sa fun t ↦ hgood_ae.mono fun ω hω ↦ ?_, ?_⟩
  · simp [narayanaInvariantProcess_def, X', hω t]
  · filter_upwards [hgood_ae] with ω hω t
    rw [narayanaInvariantProcess_def]
    refine abs_narayanaInvariantGenFun_le hu ?_
    have hg := hω t; rw [abs_of_nonneg hg.2.1, abs_of_nonneg hg.2.2.1]; linarith [hg.1, hg.2.2.2]

/-- The set of death states `{x : V → ℝ | IsGraphDeathState G x}` of a simple graph $G$ is closed
in `V → ℝ`. -/
theorem isClosed_isGraphDeathState {V : Type*} (G : SimpleGraph V) :
    IsClosed {x : V → ℝ | IsGraphDeathState G x} := by
  have heq : {x : V → ℝ | IsGraphDeathState G x} =
      ⋂ (i : V) (j : V) (_ : G.Adj i j), ({x : V → ℝ | x i ≤ 0} ∪ {x : V → ℝ | x j ≤ 0}) := by
    ext x; simp only [Set.mem_ofPred_eq, isGraphDeathState_iff, Set.mem_iInter, Set.mem_union]
    refine ⟨fun h i j hadj ↦ ?_, fun h i j hi hj _ hadj ↦ ?_⟩
    · by_contra hnot; simp only [not_or, not_le] at hnot; exact h hnot.1 hnot.2 hadj.ne hadj
    · rcases h i j hadj with hile | hjle <;> linarith
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    (isClosed_Iic.preimage (continuous_apply i)).union (isClosed_Iic.preimage (continuous_apply j))

/-- On the star graph $S_2$, a normalized probability state $x : \mathrm{Fin}\ 3 \to \mathbb{R}$
is a death state if and only if the root mass $x_0$ is absorbed at $0$ or $1$. -/
theorem isNormalizedGraphDeathState_starGraphS2_iff {x : Fin 3 → ℝ}
    (hnonneg : ∀ i, 0 ≤ x i) (hsum : ∑ i : Fin 3, x i = 1) :
    IsNormalizedGraphDeathState starGraphS2 x ↔ x 0 = 0 ∨ x 0 = 1 := by
  constructor
  · intro hdeath
    by_cases h0 : x 0 = 0
    · exact Or.inl h0
    · right
      have h0pos : 0 < x 0 := lt_of_le_of_ne (hnonneg 0) (Ne.symm h0)
      have h1 : x 1 = 0 := by
        by_contra h1ne
        exact (isGraphDeathState_iff _ _).mp hdeath.isDeathState h0pos
          (lt_of_le_of_ne (hnonneg 1) (Ne.symm h1ne)) (by decide) starGraphS2_adj_zero_one
      have h2 : x 2 = 0 := by
        by_contra h2ne
        exact (isGraphDeathState_iff _ _).mp hdeath.isDeathState h0pos
          (lt_of_le_of_ne (hnonneg 2) (Ne.symm h2ne)) (by decide) starGraphS2_adj_zero_two
      rw [Fin.sum_univ_three, h1, h2] at hsum; linarith
  · intro h01
    refine ⟨hnonneg, hsum, (isGraphDeathState_iff _ _).mpr fun i j hi hj _ hadj ↦ ?_⟩
    rw [starGraphS2_adj_iff] at hadj
    rcases h01 with h0 | h0
    · rcases hadj.2 with rfl | rfl <;> linarith
    · rw [Fin.sum_univ_three] at hsum
      have h1 : x 1 = 0 := by linarith [hnonneg 1, hnonneg 2]
      have h2 : x 2 = 0 := by linarith [hnonneg 1, hnonneg 2]
      fin_cases i <;> fin_cases j <;> simp_all

/-- If every sample path of a graph diffusion solution on a finite graph $G$ is everywhere
continuous, then the first hitting time of the death states is a stopping time with respect to the
unaugmented filtration `ℱ`. -/
theorem IsGraphDiffusionSolution.isStoppingTime_hittingTime_deathState_of_continuous {V : Type*}
    [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : G.edgeFinset → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → V → ℝ} {x₀ : V → ℝ}
    (hX : IsGraphDiffusionSolution G ℱ P B X x₀)
    (hc : ∀ ω, Continuous (fun t ↦ X t ω)) :
    IsStoppingTime ℱ (hittingAfter X {x : V → ℝ | IsGraphDeathState G x} 0) := by
  have hadp : Adapted ℱ X :=
    fun t ↦ (@measurable_pi_iff Ω V (fun _ ↦ ℝ) (ℱ t) _ _).mpr fun i ↦ hX.adapted i t
  exact hadp.isStoppingTime_hittingAfter_of_isClosed hc (isClosed_isGraphDeathState G) 0

/-- **Finite-time death-state hitting (`main.tex`, lines 100–103)**: for any weak solution
`IsGraphDiffusionSolution starGraphS2 ℱ P B X x₀` on an arbitrary filtered probability space, the
first death-state hitting time $\tau = \inf\{t \ge 0 \mid J(X(t)) \text{ is independent in } S_2\}$
is a null-augmented stopping time agreeing a.e. with an `(ℱ.ambientNullAugmentation P)`-stopping
time, is almost surely finite ($P(\tau < \infty) = 1$), satisfies $\mathbb{E}[\tau] \le 2 \log 2$,
and hits a normalized death state almost surely. -/
theorem IsGraphDiffusionSolution.hittingTime_deathState
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : starGraphS2.edgeFinset → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → Fin 3 → ℝ} {x₀ : Fin 3 → ℝ}
    (hX : IsGraphDiffusionSolution starGraphS2 ℱ P B X x₀) :
    let τ := hittingAfter X {x : Fin 3 → ℝ | IsGraphDeathState starGraphS2 x} 0
    IsStoppingTime (ℱ.nullAugment P) τ ∧
    (∃ τ' : Ω → WithTop ℝ≥0, IsStoppingTime (ℱ.ambientNullAugmentation P) τ' ∧ τ =ᵐ[P] τ') ∧
    (∀ᵐ ω ∂P, τ ω ≠ ⊤) ∧
    ∫⁻ ω, withTopNNRealToENNReal (τ ω) ∂P ≤ ENNReal.ofReal (2 * Real.log 2) ∧
    ∀ᵐ ω ∂P, IsNormalizedGraphDeathState starGraphS2 (stoppedValue X τ ω) := by
  classical
  have := hX.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB_𝒢 : IsFilteredIndepPreBrownian 𝒢 B P :=
    hX.isFilteredIndepPreBrownian.ambientNullAugmentation
  let E : Set Ω := {ω | ¬ ((∀ i : Fin 3, Continuous (fun t ↦ X t ω i)) ∧
    (∀ t : ℝ≥0, ∀ i : Fin 3, 0 ≤ X t ω i) ∧
    (∀ t : ℝ≥0, ∑ i : Fin 3, X t ω i = 1) ∧ X 0 ω = x₀)}
  obtain ⟨N, hEN, hN_meas, hN_null⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (hX.ae_continuous.and (hX.ae_nonneg.and (hX.ae_sum_eq_one.and hX.ae_init_eq))) :
      P E = 0)
  have hNc : ∀ᵐ ω ∂P, ω ∉ N := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hN_null
  have hok_of : ∀ ω, ω ∉ N → (∀ i : Fin 3, Continuous (fun t ↦ X t ω i)) ∧
      (∀ t : ℝ≥0, ∀ i : Fin 3, 0 ≤ X t ω i) ∧
      (∀ t : ℝ≥0, ∑ i : Fin 3, X t ω i = 1) ∧ X 0 ω = x₀ := fun ω hω ↦ by
    by_contra hbad; exact hω (hEN hbad)
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N then 0 else X t ω 0
  have hY_ad : Adapted 𝒢 Y := fun t ↦
    measurable_const.ite (ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null)
      ((hX.adapted 0 t).mono (ℱ.le_ambientNullAugmentation P t) le_rfl)
  have hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω) := fun ω ↦ by
    by_cases hω : ω ∈ N
    · simpa [Y, hω] using continuous_const
    · simpa [Y, hω] using (hok_of ω hω).1 0
  have hY_mem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hNc, hX.ae_mem_Icc] with ω hω hmem t
    rw [show Y t ω = X t ω 0 from ite_eq_right_iff.mpr fun h ↦ (hω h).elim]
    exact hmem t 0
  let σ : starGraphS2.edgeFinset → ℝ≥0 → Ω → ℝ :=
    fun e s ω ↦ graphDiffusionCoeff starGraphS2 0 e (X s ω)
  have hσ_bi_𝒢 : ∀ e : starGraphS2.edgeFinset, BrownianIntegrable 𝒢 P (σ e) := fun e ↦
    brownianIntegrable_mono (ℱ.le_ambientNullAugmentation P)
      ((hX.isMultiIto 0).brownianIntegrable_diff e)
  have hσ_loc : ∀ e : starGraphS2.edgeFinset, LocallyBrownianIntegrable 𝒢 P (σ e) := fun e ↦
    (hσ_bi_𝒢 e).locallyBrownianIntegrable
  have hY_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω = Y 0 ω + multiLocalItoIntegral hB_𝒢 σ t ω := by
    have hcont_rhs : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y 0 ω + multiLocalItoIntegral hB_𝒢 σ t ω) :=
      (hB_𝒢.ae_continuous_multiLocalItoIntegral hX.ae_continuous_B_coord hσ_loc).mono
        fun _ h ↦ continuous_const.add h
    have h_ae_t (t : ℝ≥0) : Y t =ᵐ[P] fun ω ↦ Y 0 ω + multiLocalItoIntegral hB_𝒢 σ t ω := by
      have hloc_ind := (hB_𝒢.multiLocalItoIntegral_eq_indepMultiIto_indist
        hX.ae_continuous_B_coord hσ_bi_𝒢).ae_eq_eval t
      have h_ito_eq : ∀ᵐ ω ∂P, ∀ e : starGraphS2.edgeFinset,
          (hB_𝒢.coord_isFilteredPreBrownianReal e).itoIntegral (σ e) t ω =
            (hX.coord_isFilteredPreBrownianReal e).itoIntegral (σ e) t ω := by
        rw [ae_all_iff]; intro e
        exact ((hX.coord_isFilteredPreBrownianReal e).itoIntegral_ambientNullAugmentation_indist
          (hX.ae_continuous_B_coord e) ((hX.isMultiIto 0).brownianIntegrable_diff e)).ae_eq_eval t
      filter_upwards [hNc, (hX.isMultiIto 0).ae_eq t, hX.ae_init_eq, hloc_ind, h_ito_eq]
        with ω hω hito hinit hloc hito_e
      have hYt : Y t ω = X t ω 0 := ite_eq_right_iff.mpr fun h ↦ (hω h).elim
      have hY0 : Y 0 ω = x₀ 0 := by
        rw [show Y 0 ω = X 0 ω 0 from ite_eq_right_iff.mpr fun h ↦ (hω h).elim, congrFun hinit 0]
      have hloc' : multiLocalItoIntegral hB_𝒢 σ t ω =
          ∑ e : starGraphS2.edgeFinset,
            (hB_𝒢.coord_isFilteredPreBrownianReal e).itoIntegral (σ e) t ω := by
        have h' : multiLocalItoIntegral hB_𝒢 σ t ω = indepMultiIto hB_𝒢 σ t ω := hloc
        rwa [indepMultiIto_apply] at h'
      rw [hYt, hY0, hloc', Finset.sum_congr rfl fun e _ ↦ hito_e e]
      simpa only [integral_zero, add_zero] using hito
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
    filter_upwards [hcont_rhs, (ae_ball_iff hDc).2 fun t _ ↦ h_ae_t t] with ω hc_rhs heq
    exact funext_iff.mp (Continuous.ext_on hDd (hY_cont ω) hc_rhs heq)
  have hσ_sq : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, Y s ω ∈ Set.Ioo (0 : ℝ) 1 →
      ∑ e : starGraphS2.edgeFinset, (σ e s ω) ^ 2 = Y s ω * (1 - Y s ω) := by
    filter_upwards [hNc] with ω hω s _
    have hnn := (hok_of ω hω).2.1 s
    have hsum := (hok_of ω hω).2.2.1 s
    rw [Fin.sum_univ_three] at hsum
    have hYs : Y s ω = X s ω 0 := ite_eq_right_iff.mpr fun h ↦ (hω h).elim
    rw [univ_edgeFinset_starGraphS2, Finset.sum_pair edge01S2_ne_edge02S2]
    dsimp only [σ]
    rw [(graphDiffusionCoeff_starGraphS2 (X s ω)).1,
      (graphDiffusionCoeff_starGraphS2 (X s ω)).2.1,
      Real.sq_sqrt (mul_nonneg (hnn 0) (hnn 1)),
      Real.sq_sqrt (mul_nonneg (hnn 0) (hnn 2)), hYs]
    have h12 : X s ω 1 + X s ω 2 = 1 - X s ω 0 := by linarith
    calc X s ω 0 * X s ω 1 + X s ω 0 * X s ω 2
        = X s ω 0 * (X s ω 1 + X s ω 2) := by ring
      _ = X s ω 0 * (1 - X s ω 0) := by rw [h12]
  obtain ⟨hτY_stop, hτY_fin, hτY_lint⟩ :=
    ae_ne_top_hittingAfter_boundary_of_multiLocalIto hB_𝒢 hX.ae_continuous_B_coord
      hY_ad hY_cont hY_mem hσ_loc hY_eq hσ_sq
  let τ := hittingAfter X {x : Fin 3 → ℝ | IsGraphDeathState starGraphS2 x} 0
  let τY := hittingAfter Y ({(0 : ℝ), 1} : Set ℝ) 0
  have hτ_eq_τY : τ =ᵐ[P] τY := by
    filter_upwards [hNc] with ω hω
    have hok := hok_of ω hω
    have hiff (t : ℝ≥0) : X t ω ∈ {x : Fin 3 → ℝ | IsGraphDeathState starGraphS2 x} ↔
        Y t ω ∈ ({(0 : ℝ), 1} : Set ℝ) := by
      have hYt : Y t ω = X t ω 0 := ite_eq_right_iff.mpr fun h ↦ (hω h).elim
      rw [Set.mem_ofPred_eq, hYt, Set.mem_insert_iff, Set.mem_singleton_iff,
        ← isNormalizedGraphDeathState_starGraphS2_iff (hok.2.1 t) (hok.2.2.1 t)]
      exact ⟨fun hd ↦ ⟨hok.2.1 t, hok.2.2.1 t, hd⟩, fun hnd ↦ hnd.isDeathState⟩
    simp only [τ, τY, hittingAfter_def]
    have hset : {i : ℝ≥0 | 0 ≤ i ∧ X i ω ∈ {x : Fin 3 → ℝ | IsGraphDeathState starGraphS2 x}} =
        {i : ℝ≥0 | 0 ≤ i ∧ Y i ω ∈ ({(0 : ℝ), 1} : Set ℝ)} := by
      ext i; exact and_congr_right fun _ ↦ hiff i
    have hex :
        (∃ j : ℝ≥0, 0 ≤ j ∧ X j ω ∈ {x : Fin 3 → ℝ | IsGraphDeathState starGraphS2 x}) ↔
          (∃ j : ℝ≥0, 0 ≤ j ∧ Y j ω ∈ ({(0 : ℝ), 1} : Set ℝ)) :=
      exists_congr fun j ↦ by rw [hiff j]
    split_ifs with h1 h2 h2
    · rw [hset]
    · exact (h2 (hex.mp h1)).elim
    · exact (h1 (hex.mpr h2)).elim
    · rfl
  have hτ_stop_null : IsStoppingTime (ℱ.nullAugment P) τ := fun t ↦ by
    obtain ⟨_, s, hs_meas, hst⟩ :=
      (ℱ.measurableSet_ambientNullAugmentation_iff P t {ω | τY ω ≤ t}).mp (hτY_stop t)
    have hle_ae : {ω | τ ω ≤ (t : WithTop ℝ≥0)} =ᵐ[P] {ω | τY ω ≤ (t : WithTop ℝ≥0)} :=
      hτ_eq_τY.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hω]
    exact (ℱ.measurableSet_nullAugment_iff P t _).mpr ⟨s, hs_meas, hle_ae.trans hst⟩
  have hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := by filter_upwards [hτ_eq_τY, hτY_fin] with ω hω hfin; rwa [hω]
  have hτ_lint : ∫⁻ ω, withTopNNRealToENNReal (τ ω) ∂P ≤ ENNReal.ofReal (2 * Real.log 2) := by
    rw [lintegral_congr_ae (hτ_eq_τY.mono fun ω hω ↦ congrArg withTopNNRealToENNReal hω)]
    exact hτY_lint
  have hτ_death : ∀ᵐ ω ∂P, IsNormalizedGraphDeathState starGraphS2 (stoppedValue X τ ω) := by
    filter_upwards [hNc, hτ_eq_τY, hτY_fin] with ω hω hτ_eq hfin
    have hok := hok_of ω hω
    obtain ⟨u, hu_eq, _, hu_mem⟩ :=
      isClosed_pair_zero_one.exists_hittingAfter_eq (hY_cont ω) hfin
    have hstop : stoppedValue X τ ω = X u ω := by simp only [stoppedValue, hτ_eq.trans hu_eq]; rfl
    have hYu : Y u ω = X u ω 0 := ite_eq_right_iff.mpr fun h ↦ (hω h).elim
    rw [hstop, isNormalizedGraphDeathState_starGraphS2_iff (hok.2.1 u) (hok.2.2.1 u), ← hYu]
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hu_mem
  exact ⟨hτ_stop_null, ⟨τY, hτY_stop, hτ_eq_τY⟩, hτ_fin, hτ_lint, hτ_death⟩

/-- **Optional stopping for the Narayana polynomial invariants $Y_n(X(\tau))$**
(`main.tex`, lines 100–103 and 159: "$EY_n(\tau) = Y_n(0)$"): for any weak solution $X$ to the
$S_2$ graph diffusion SDE and $\tau = \inf\{t \ge 0 \mid J(X(t)) \text{ is independent in } S_2\}$,
$\mathbb{E}[Y_n(X(\tau))] = Y_n(x_0)$ for every $n \in \mathbb{N}$. -/
theorem IsGraphDiffusionSolution.integral_eval_narayanaMartingalePoly_stopped
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : starGraphS2.edgeFinset → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → Fin 3 → ℝ} {x₀ : Fin 3 → ℝ}
    (hX : IsGraphDiffusionSolution starGraphS2 ℱ P B X x₀) (n : ℕ) :
    let τ := hittingAfter X {x : Fin 3 → ℝ | IsGraphDeathState starGraphS2 x} 0
    (∫ ω, MvPolynomial.eval (stoppedValue X τ ω) (narayanaMartingalePoly n) ∂P) =
      MvPolynomial.eval x₀ (narayanaMartingalePoly n) := by
  intro τ
  have := hX.isProbabilityMeasure
  obtain ⟨_, ⟨τ', hτ', hτ_eq⟩, hfin, _, _⟩ := hX.hittingTime_deathState
  have hτ'_fin : ∀ᵐ ω ∂P, τ' ω ≠ ⊤ := by
    filter_upwards [hτ_eq, hfin] with ω hω hf; rwa [← hω]
  let C : ℝ := ∑ i ∈ Icc 1 (n - 1), (n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ)
  have hcont : ∀ᵐ ω ∂P,
      Continuous (fun t ↦ MvPolynomial.eval (X t ω) (narayanaMartingalePoly n)) := by
    filter_upwards [hX.ae_continuous] with ω hω
    simp_rw [eval_narayanaMartingalePoly]
    exact continuous_sum_finset (Icc 1 (n - 1)) fun i _ ↦
      (continuous_const.mul ((hω 1).pow i)).mul ((hω 2).pow (n - i))
  have hbdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      |MvPolynomial.eval (X t ω) (narayanaMartingalePoly n)| ≤ C := by
    filter_upwards [hX.ae_mem_Icc] with ω hmem t
    rw [eval_narayanaMartingalePoly]
    refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hpow1 : |X t ω 1 ^ i| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (hmem t 1).1 i)]; exact pow_le_one₀ (hmem t 1).1 (hmem t 1).2
    have hpow2 : |X t ω 2 ^ (n - i)| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (hmem t 2).1 (n - i))]
      exact pow_le_one₀ (hmem t 2).1 (hmem t 2).2
    have hc_nonneg : 0 ≤ (n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ) := by positivity
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc_nonneg, abs_pow, abs_neg, abs_one, one_pow,
      mul_one]
    calc ((n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ)) * |X t ω 1 ^ i| * |X t ω 2 ^ (n - i)|
        ≤ ((n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ)) * 1 * 1 := by gcongr
      _ = (n.choose i : ℝ) * ((n - 2).choose (i - 1) : ℝ) := by ring
  have host := integral_stoppedValue_eq_integral_zero_of_bdd_continuous_ae
    (hX.martingale_narayanaMartingalePoly n) hcont hbdd hτ' hτ'_fin
  have hstop_ae :
      (fun ω ↦ MvPolynomial.eval (stoppedValue X τ ω) (narayanaMartingalePoly n)) =ᵐ[P]
        stoppedValue (fun t ω ↦ MvPolynomial.eval (X t ω) (narayanaMartingalePoly n)) τ' := by
    filter_upwards [hτ_eq] with ω hω; dsimp only [stoppedValue, τ]; rw [hω]
  have h0_ae : (fun ω ↦ MvPolynomial.eval (X 0 ω) (narayanaMartingalePoly n)) =ᵐ[P]
      fun _ ↦ MvPolynomial.eval x₀ (narayanaMartingalePoly n) := by
    filter_upwards [hX.ae_init_eq] with ω hω; rw [hω]
  rw [integral_congr_ae hstop_ae, host, integral_congr_ae h0_ae, integral_const, probReal_univ,
    one_smul]

/-- **End-to-End Fundamental Equation for an $S_2$ Graph Diffusion Solution**
(`main.tex`, Eq. (2), (6)–(8)):
given any weak solution $X$ to the star-graph $S_2$ Itô SDE on an arbitrary filtered probability
space $(\Omega, m_\Omega, \mathcal{F}, P)$ and its first death-state hitting time $\tau$, for every
$|u| < 1/4$ the pushforward law $\mu = P \circ X_1(\tau)^{-1}$ satisfies
$$\int_{x \in [0, 1]} \left(x u + \frac{1 - u}{2}\left(1 -
\sqrt{1 + \frac{4 x u}{(1 - u)^2}}\right)\right) d\mu(x) =
u X_1(0) + \frac{1 - u(X_1(0) + X_2(0))}{2}\left(1 -
\sqrt{1 + \frac{4 u X_1(0)}{(1 - u(X_1(0) + X_2(0)))^2}}\right).$$ -/
theorem IsGraphDiffusionSolution.fundamental_equation_deathState_law
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : starGraphS2.edgeFinset → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → Fin 3 → ℝ} {x₀ : Fin 3 → ℝ}
    (hX : IsGraphDiffusionSolution starGraphS2 ℱ P B X x₀) {u : ℝ} (hu : |u| < 1 / 4) :
    let τ := hittingAfter X {x : Fin 3 → ℝ | IsGraphDeathState starGraphS2 x} 0
    let μ : Measure ℝ := Measure.map (fun ω ↦ stoppedValue X τ ω 1) P
    (∫ x in Set.Icc (0 : ℝ) 1,
      (x * u + (1 - u) / 2 * (1 - Real.sqrt (1 + 4 * x * u / (1 - u) ^ 2))) ∂μ) =
      u * x₀ 1 + (1 - u * (x₀ 1 + x₀ 2)) / 2 *
        (1 - Real.sqrt (1 + 4 * u * x₀ 1 / (1 - u * (x₀ 1 + x₀ 2)) ^ 2)) := by
  intro τ _
  have := hX.isProbabilityMeasure
  obtain ⟨_, ⟨τ', hτ', hτ_eq⟩, hfin, _, hdeath⟩ := hX.hittingTime_deathState
  have hτ'_fin : ∀ᵐ ω ∂P, τ' ω ≠ ⊤ := by
    filter_upwards [hτ_eq, hfin] with ω hω hf; rwa [← hω]
  have hx12 : x₀ 1 + x₀ 2 ≤ 1 := by
    have hsum := hX.init_sum_eq_one
    rw [Fin.sum_univ_three] at hsum; linarith [hX.init_nonneg 0]
  have hmeas_coord : ∀ i : Fin 3, AEMeasurable (fun ω ↦ stoppedValue X τ ω i) P := by
    intro i
    have hsm := aestronglyMeasurable_stoppedValue_of_continuous_ae (hX.stronglyAdapted i)
      (hX.ae_continuous_coord i) hτ' hτ'_fin
    refine hsm.aemeasurable.congr ?_
    filter_upwards [hτ_eq] with ω hω; dsimp only [stoppedValue, τ]; rw [hω]
  exact _root_.Papers.arxiv_2412_14777.fundamental_equation_deathState_law (P := P)
    (X_tau := stoppedValue X τ) (x0 := x₀) (hX.init_nonneg 1) (hX.init_nonneg 2) hx12
    (hmeas_coord 1) (hmeas_coord 2) hdeath
    (fun m ↦ hX.integral_eval_narayanaMartingalePoly_stopped (m + 2)) hu

/-- **Direct combinatorial bridge between Narayana martingale invariants and plane unlabeled trees**
(`main.tex`, abstract, lines 19–22, 38–40, 156, 200): for every $n \ge 2$, the coefficients of
$\frac{1}{n} Y_n$ are signed counts `planeTreeCount n i` of genuine plane unlabeled trees with
$n$ nodes and $i$ leaves. -/
theorem inv_smul_narayanaMartingalePoly_eq_sum_planeTreeCount {n : ℕ} (hn : 2 ≤ n) :
    C ((1 : ℝ) / (n : ℝ)) * narayanaMartingalePoly n =
      ∑ i ∈ Icc 1 (n - 1),
        C ((planeTreeCount n i : ℝ) * (-1 : ℝ) ^ i) *
          MvPolynomial.X 1 ^ i * MvPolynomial.X 2 ^ (n - i) := by
  rw [inv_smul_narayanaMartingalePoly_eq_sum_narayanaNumber hn]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [planeTreeCount_eq_narayanaNumber hn (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2]

/-! ### Death-state coefficients, stationary solutions, and Wright–Fisher witness -/

/-- In any death state of a finite graph $G$, every graph diffusion coefficient vanishes:
$\sigma_{i,e}(x) = 0$ for all vertices $i$ and edges $e$. -/
theorem graphDiffusionCoeff_eq_zero_of_isNormalizedGraphDeathState {V : Type*} [Fintype V]
    [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ}
    (hx : IsNormalizedGraphDeathState G x) (i : V) (e : G.edgeFinset) :
    graphDiffusionCoeff G i e x = 0 := by
  rw [graphDiffusionCoeff_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hadj : G.Adj i j := (G.mem_neighborFinset i j).mp hj
  have hprod : x i * x j = 0 := by
    by_contra hne
    have hi : 0 < x i := lt_of_le_of_ne (hx.nonneg i) (fun h ↦ hne (by simp [← h]))
    have hj' : 0 < x j := lt_of_le_of_ne (hx.nonneg j) (fun h ↦ hne (by simp [← h]))
    exact (isGraphDeathState_iff G x).mp hx.isDeathState hi hj' hadj.ne hadj
  split_ifs <;> simp [hprod]

private lemma brownianIntegrable_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] :
    BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) := by
  refine ⟨(stronglyAdapted_const ℱ (0 : ℝ)).isStronglyPredictable_of_continuous
    (fun _ ↦ continuous_const), fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  exact memLp_const (0 : ℝ)

/-- Every normalized death state $x_0$ of a finite graph $G$ is a stationary solution
$X(t, \omega) \equiv x_0$ to the graph diffusion SDE `IsGraphDiffusionSolution G` for any
independent filtered continuous Brownian driver $B$. -/
theorem IsGraphDiffusionSolution.const_of_isNormalizedGraphDeathState {V : Type*} [Fintype V]
    [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : G.edgeFinset → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ᵐ ω ∂P, ∀ e : G.edgeFinset, Continuous (fun t : ℝ≥0 ↦ B e t ω))
    {x₀ : V → ℝ} (hx₀ : IsNormalizedGraphDeathState G x₀) :
    IsGraphDiffusionSolution G ℱ P B (fun _ _ ↦ x₀) x₀ where
  isFilteredIndepPreBrownian := hB
  ae_continuous_B := hcB
  ae_nonneg := .of_forall fun _ _ i ↦ hx₀.nonneg i
  ae_sum_eq_one := .of_forall fun _ _ ↦ hx₀.sum_eq_one
  ae_continuous := .of_forall fun _ _ ↦ continuous_const
  ae_init_eq := .of_forall fun _ ↦ rfl
  isMultiIto i := by
    have := hB.isProbabilityMeasure
    have hcoeff_zero (e : G.edgeFinset) :
        (fun (_ : ℝ≥0) (_ : Ω) ↦ graphDiffusionCoeff G i e x₀) = fun _ _ ↦ 0 := by
      ext _ _; exact graphDiffusionCoeff_eq_zero_of_isNormalizedGraphDeathState hx₀ i e
    refine isMultiItoProcess_iff.mpr
      ⟨stronglyMeasurable_const, memLp_const _,
        (stronglyAdapted_const ℱ (x₀ i)).isStronglyPredictable_of_continuous
          fun _ ↦ continuous_const,
        .of_forall fun _ ↦ continuous_const, fun _ ↦ memLp_const _,
        brownianIntegrable_zero,
        fun e ↦ (hcoeff_zero e) ▸ brownianIntegrable_zero,
        fun t ↦ ?_⟩
    have hzero_e : ∀ᵐ ω ∂P, ∀ e : G.edgeFinset,
        (hB.coord_isFilteredPreBrownianReal e).itoIntegral
          (fun _ _ ↦ graphDiffusionCoeff G i e x₀) t ω = 0 := by
      rw [ae_all_iff]; intro e; rw [hcoeff_zero e]
      exact ((hB.coord_isFilteredPreBrownianReal e).itoIntegral_zero_indist
        (hcB.mono fun _ h ↦ h e)).ae_eq_eval t
    filter_upwards [hzero_e] with ω hω
    simp only [integral_zero, add_zero, hω, Finset.sum_const_zero]

private lemma isMultiItoProcess_starGraphS2_const_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : starGraphS2.edgeFinset → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc01 : ∀ᵐ ω ∂P, Continuous (fun t ↦ B edge01S2 t ω))
    (hc02 : ∀ᵐ ω ∂P, Continuous (fun t ↦ B edge02S2 t ω))
    {σY Z : ℝ≥0 → Ω → ℝ} (hσY_bi : BrownianIntegrable ℱ P σY)
    (hZ_sa : StronglyAdapted ℱ Z) (hZ_cont : ∀ ω, Continuous (fun t ↦ Z t ω))
    (hZ_bdd : ∀ t ω, ‖Z t ω‖ ≤ 1) (z₀ c : ℝ)
    (σi : starGraphS2.edgeFinset → ℝ≥0 → Ω → ℝ)
    (hσ1 : σi edge01S2 = fun s ω ↦ c * σY s ω) (hσ2 : σi edge02S2 = fun _ _ ↦ 0)
    (hZ_eq : ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
      Z t ω = z₀ + c * (hB.coord_isFilteredPreBrownianReal edge01S2).itoIntegral σY t ω) :
    IsMultiItoProcess ℱ B P (fun e ↦ hB.coord_isFilteredPreBrownianReal e)
      Z (fun _ ↦ z₀) (fun _ _ ↦ 0) σi := by
  have := hB.isProbabilityMeasure
  have hmem_pair (e : starGraphS2.edgeFinset) : e = edge01S2 ∨ e = edge02S2 := by
    have hm : e ∈ ({edge01S2, edge02S2} : Finset starGraphS2.edgeFinset) := by
      rw [← univ_edgeFinset_starGraphS2]; exact Finset.mem_univ e
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  refine isMultiItoProcess_iff.mpr
    ⟨stronglyMeasurable_const, memLp_const _, hZ_sa.isStronglyPredictable_of_continuous hZ_cont,
      .of_forall hZ_cont, fun t ↦ MemLp.of_bound ((hZ_sa t).mono (ℱ.le t)).aestronglyMeasurable 1
        (.of_forall (hZ_bdd t)),
      brownianIntegrable_zero,
      fun e ↦ (hmem_pair e).elim (fun h ↦ h ▸ hσ1 ▸ hσY_bi.const_mul c)
        (fun h ↦ h ▸ hσ2 ▸ brownianIntegrable_zero),
      fun t ↦ ?_⟩
  have hc01' := ((hB.coord_isFilteredPreBrownianReal edge01S2).itoIntegral_const_mul_indist
    hc01 hσY_bi c).ae_eq_eval t
  have hz02 :=
    ((hB.coord_isFilteredPreBrownianReal edge02S2).itoIntegral_zero_indist hc02).ae_eq_eval t
  filter_upwards [hZ_eq t, hc01', hz02] with ω hdec hc hz
  have hc' : (hB.coord_isFilteredPreBrownianReal edge01S2).itoIntegral (fun s ω ↦ c * σY s ω)
      t ω = c * (hB.coord_isFilteredPreBrownianReal edge01S2).itoIntegral σY t ω := hc
  have hz' : (hB.coord_isFilteredPreBrownianReal edge02S2).itoIntegral 0 t ω = 0 := hz
  simp only [integral_zero, add_zero]
  rw [univ_edgeFinset_starGraphS2, Finset.sum_pair edge01S2_ne_edge02S2, hσ1, hσ2]
  change Z t ω = z₀ + ((hB.coord_isFilteredPreBrownianReal edge01S2).itoIntegral
    (fun s ω ↦ c * σY s ω) t ω + (hB.coord_isFilteredPreBrownianReal edge02S2).itoIntegral 0 t ω)
  rw [hc', hz', add_zero]; exact hdec

/-- **Joint non-vacuity witness for `IsGraphDiffusionSolution starGraphS2` and its end-to-end
fundamental equation**, exhibited via a genuine interior non-death diffusing Wright–Fisher
solution $X(t, \omega) = (Y_t(\omega), 1 - Y_t(\omega), 0)$ starting at $x_0 = (1/2, 1/2, 0)$
with first death-state hitting time $\tau$ and $u = 1/8$. -/
theorem nonvacuous_graphDiffusionSolution_fundamental_equation :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (B : starGraphS2.edgeFinset → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → Fin 3 → ℝ) (x₀ : Fin 3 → ℝ)
      (τ : Ω → WithTop ℝ≥0) (u : ℝ),
      0 < x₀ 0 ∧ 0 < x₀ 1 ∧ ¬ IsNormalizedGraphDeathState starGraphS2 x₀ ∧
      IsGraphDiffusionSolution starGraphS2 ℱ P B X x₀ ∧
      (∃ t : ℝ≥0, ∃ ω : Ω, X t ω ≠ x₀) ∧
      τ = hittingAfter X {x : Fin 3 → ℝ | IsGraphDeathState starGraphS2 x} 0 ∧
      IsStoppingTime ℱ τ ∧
      (∀ᵐ ω ∂P, τ ω ≠ ⊤) ∧
      (∀ᵐ ω ∂P, IsNormalizedGraphDeathState starGraphS2 (stoppedValue X τ ω)) ∧
      |u| < 1 / 4 ∧ u ≠ 0 ∧
      (∫ x in Set.Icc (0 : ℝ) 1,
        (x * u + (1 - u) / 2 * (1 - Real.sqrt (1 + 4 * x * u / (1 - u) ^ 2)))
          ∂(Measure.map (fun ω ↦ stoppedValue X τ ω 1) P)) =
        u * x₀ 1 + (1 - u * (x₀ 1 + x₀ 2)) / 2 *
          (1 - Real.sqrt (1 + 4 * u * x₀ 1 / (1 - u * (x₀ 1 + x₀ 2)) ^ 2)) := by
  let Ω := starGraphS2.edgeFinset → ℕ → C(unitInterval, ℝ)
  let P := piGluedWienerMeasure starGraphS2.edgeFinset
  let B := piGluedWienerProcess starGraphS2.edgeFinset
  let ℱ₀ := Filtration.natural (fun u (ω : Ω) (i : starGraphS2.edgeFinset) ↦ B i u ω) fun u ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  let ℱ := ℱ₀.ambientNullAugmentation P
  obtain ⟨hB, Y, hcB, hY_ad, hY_cont, hY_mem, hY_zero, hY_ito, hY_nonconst⟩ :=
    exists_wrightFisher_half_itoProcess edge01S2
  let X : ℝ≥0 → Ω → Fin 3 → ℝ := fun t ω ↦ ![Y t ω, 1 - Y t ω, 0]
  let x₀ : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
  let σY : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.sqrt (Y s ω * (1 - Y s ω))
  have hσY_bi := hY_ito.brownianIntegrable_diffusion
  have hnot_death : ¬ IsNormalizedGraphDeathState starGraphS2 x₀ := fun hd ↦
    (isGraphDeathState_iff _ _).mp hd.isDeathState (i := 0) (j := 1)
      (by norm_num [x₀]) (by norm_num [x₀]) (by decide) starGraphS2_adj_zero_one
  have hX_cont_all : ∀ ω, Continuous (fun t ↦ X t ω) := fun ω ↦ continuous_pi fun i ↦ by
    fin_cases i
    · exact hY_cont ω
    · exact continuous_const.sub (hY_cont ω)
    · exact continuous_const
  have hc01 : ∀ᵐ ω ∂P, Continuous (fun t ↦ B edge01S2 t ω) := hcB.mono fun _ h ↦ h edge01S2
  have hc02 : ∀ᵐ ω ∂P, Continuous (fun t ↦ B edge02S2 t ω) := hcB.mono fun _ h ↦ h edge02S2
  have h_ito0 : IsMultiItoProcess ℱ B P (fun e ↦ hB.coord_isFilteredPreBrownianReal e)
      (fun t ω ↦ X t ω 0) (fun _ ↦ x₀ 0) (fun _ _ ↦ 0)
      (fun e t ω ↦ graphDiffusionCoeff starGraphS2 0 e (X t ω)) :=
    isMultiItoProcess_starGraphS2_const_mul hB hc01 hc02 hσY_bi hY_ad.stronglyAdapted hY_cont
      (fun t ω ↦ by rw [Real.norm_of_nonneg (hY_mem t ω).1]; exact (hY_mem t ω).2)
      (x₀ 0) 1 _
      (by ext s ω; rw [(graphDiffusionCoeff_starGraphS2 (X s ω)).1]; dsimp only [X, σY]; simp)
      (by ext s ω; rw [(graphDiffusionCoeff_starGraphS2 (X s ω)).2.1]; simp [X])
      (fun t ↦ (hY_ito.ae_eq_decomp t).mono fun ω hdec ↦ by
        have hx : x₀ 0 = 1 / 2 := by norm_num [x₀]
        simpa only [integral_zero, add_zero, one_mul, hx] using hdec)
  have h_ito1 : IsMultiItoProcess ℱ B P (fun e ↦ hB.coord_isFilteredPreBrownianReal e)
      (fun t ω ↦ X t ω 1) (fun _ ↦ x₀ 1) (fun _ _ ↦ 0)
      (fun e t ω ↦ graphDiffusionCoeff starGraphS2 1 e (X t ω)) :=
    isMultiItoProcess_starGraphS2_const_mul hB hc01 hc02 hσY_bi
      (fun t ↦ stronglyMeasurable_const.sub (hY_ad.stronglyAdapted t))
      (fun ω ↦ continuous_const.sub (hY_cont ω))
      (fun t ω ↦ by
        change ‖1 - Y t ω‖ ≤ 1
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (hY_mem t ω).2)]; linarith [(hY_mem t ω).1])
      (x₀ 1) (-1) _
      (by
        ext s ω; rw [(graphDiffusionCoeff_starGraphS2 (X s ω)).2.2.1]
        dsimp only [X, σY]; simp [mul_comm])
      (by ext s ω; exact (graphDiffusionCoeff_starGraphS2 (X s ω)).2.2.2.1)
      (fun t ↦ (hY_ito.ae_eq_decomp t).mono fun ω hdec ↦ by
        have hdec' : Y t ω = 1 / 2 + (∫ _ : ℝ≥0, (0 : ℝ) ∂timeMeasure t) +
            (hB.coord_isFilteredPreBrownianReal edge01S2).itoIntegral σY t ω := hdec
        simp only [integral_zero, add_zero] at hdec'
        change 1 - Y t ω = 1 / 2 + (-1) * _
        rw [hdec']; ring)
  have h_ito2 : IsMultiItoProcess ℱ B P (fun e ↦ hB.coord_isFilteredPreBrownianReal e)
      (fun t ω ↦ X t ω 2) (fun _ ↦ x₀ 2) (fun _ _ ↦ 0)
      (fun e t ω ↦ graphDiffusionCoeff starGraphS2 2 e (X t ω)) :=
    isMultiItoProcess_starGraphS2_const_mul hB hc01 hc02 hσY_bi (stronglyAdapted_const _ 0)
      (fun _ ↦ continuous_const) (fun _ _ ↦ by norm_num [X]) (x₀ 2) 0 _
      (by ext s ω; rw [(graphDiffusionCoeff_starGraphS2 (X s ω)).2.2.2.2.1]; simp)
      (by ext s ω; rw [(graphDiffusionCoeff_starGraphS2 (X s ω)).2.2.2.2.2]; simp [X])
      (fun _ ↦ .of_forall fun _ ↦ by change (0 : ℝ) = 0 + 0 * _; norm_num)
  have hX_sol : IsGraphDiffusionSolution starGraphS2 ℱ P B X x₀ :=
    { isFilteredIndepPreBrownian := hB
      ae_continuous_B := hcB
      ae_nonneg := .of_forall fun ω t i ↦ by
        fin_cases i
        · exact (hY_mem t ω).1
        · exact sub_nonneg.mpr (hY_mem t ω).2
        · simp [X]
      ae_sum_eq_one := .of_forall fun ω t ↦ by rw [Fin.sum_univ_three]; simp [X]
      ae_continuous := .of_forall fun ω i ↦ (continuous_apply i).comp (hX_cont_all ω)
      ae_init_eq := .of_forall fun ω ↦ by
        ext i; fin_cases i <;> simp [X, x₀, hY_zero ω]; norm_num
      isMultiIto := fun i ↦ by fin_cases i; exacts [h_ito0, h_ito1, h_ito2] }
  have hnonconst : ∃ t : ℝ≥0, ∃ ω, X t ω ≠ x₀ := by
    obtain ⟨t, ω, hne⟩ := hY_nonconst
    exact ⟨t, ω, fun heq ↦ hne (by simpa [X, x₀] using congrFun heq 0)⟩
  let τ := hittingAfter X {x : Fin 3 → ℝ | IsGraphDeathState starGraphS2 x} 0
  have hτ_stop := hX_sol.isStoppingTime_hittingTime_deathState_of_continuous hX_cont_all
  obtain ⟨_, _, hτ_fin, _, hτ_death⟩ := hX_sol.hittingTime_deathState
  refine ⟨Ω, inferInstance, ℱ, P, B, X, x₀, τ, (1 / 8 : ℝ),
    by norm_num [x₀], by norm_num [x₀], hnot_death, hX_sol, hnonconst, rfl, hτ_stop,
    hτ_fin, hτ_death, by norm_num, by norm_num,
      hX_sol.fundamental_equation_deathState_law (by norm_num)⟩

end StarGraphEndToEnd

end

end Papers.arxiv_2412_14777
