module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed El Alaoui, "Near-optimal shattering
   in the Ising pure p -spin and rarity of solutions returned by stable algorithms",
   arXiv:2412.03511, https://arxiv.org/abs/2412.03511, DOI:
   https://doi.org/10.1016/j.spa.2025.104792. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03511.ExceptionalCore
public import Papers.arxiv_2412_03511.GaussianOverlap

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Algorithmic Rarity, Lemma 5.2, Theorem 1.2, and Remark 1.3

Formalization (under standard Lean axioms) of Lemma 5.2 (`lem:chiN`), Theorem 1.2 (`thm:main2`),
and Remark 1.3 (together with unbounded radial-projection generalizations removing the
$\sqrt{BN}$ hypothesis) of Ahmed El Alaoui, *Near-optimal shattering in the Ising pure $p$-spin
and rarity of solutions returned by stable algorithms* (`arXiv:2412.03511`), built on the core
exceptional-set framework of `Papers.arxiv_2412_03511.ExceptionalCore`.

## Main declarations

- `Papers.arxiv_2412_03511.chiN_continuousOn`, `Papers.arxiv_2412_03511.chiN_antitoneOn`,
  `Papers.arxiv_2412_03511.chiN_lipschitzOnWith`, `Papers.arxiv_2412_03511.chiN_concentration`,
  `Papers.arxiv_2412_03511.chiN_regularity_and_concentration`:
  Lemma 5.2 (`lem:chiN`) regularity and valid concentration with denominator $8 B L^2$.
- `Papers.arxiv_2412_03511.not_chiN_unitScale_concentration`:
  counterexample disproving the printed $B$-omitting bound $2 e^{-Nt^2 / (8L^2)}$.
- `Papers.arxiv_2412_03511.rare_solutions_of_lipschitz_algorithm`,
  `Papers.arxiv_2412_03511.rare_solutions_of_lipschitz_algorithm_unbounded`:
  Theorem 1.2 (`thm:main2`) for $L$-Lipschitz $\mathcal{A}$ (both under
  $\|\mathcal{A}(\mathbf{G})\| \le \sqrt{BN}$ and without boundedness via `radialProj`).
- `Papers.arxiv_2412_03511.gibbsMeasure_energyNearLevelSet_uniform_comparison`,
  `Papers.arxiv_2412_03511.remark_1_3_energyNearLevelSet_rarity`,
  `Papers.arxiv_2412_03511.remark_1_3_energyNearLevelSet_rarity_unbounded`:
  Remark 1.3 uniform comparison, $\mathbb{E}[|E_{\mathrm{near}}| / |S_{\beta,\varepsilon}|]
  \le e^{-c_0 N}$, and algorithmic failure bounds on $S_{\beta,\varepsilon}(\mathbf{G})$.

## Source correspondence

- `main.tex` (`arXiv:2412.03511`):
  - Section 1, Theorem 1.2 (`thm:main2`), lines 204–213, and Section 5, lines 533–579:
    `rare_solutions_of_lipschitz_algorithm`, `rare_solutions_of_lipschitz_algorithm_unbounded`.
  - Section 1, Remark 1.3, lines 215–217:
    `gibbsMeasure_energyNearLevelSet_uniform_comparison`, `remark_1_3_energyNearLevelSet_rarity`,
    `remark_1_3_energyNearLevelSet_rarity_unbounded`.
  - Section 5, Lemma 5.2 (`lem:chiN`), lines 518–531: `chiN_continuousOn`, `chiN_antitoneOn`,
    `chiN_lipschitzOnWith`, `chiN_concentration`, `chiN_regularity_and_concentration`,
    `not_chiN_unitScale_concentration`.

## Formalization Notes

- Lemma 5.2 (line 527) prints $2 e^{-Nt^2 / (8L^2)}$ without the factor $B$ from
  $\sup_{\mathbf{G}} \|\mathcal{A}(\mathbf{G})\| \le \sqrt{BN}$.
  `not_chiN_unitScale_concentration` disproves this bound; `chiN_concentration` establishes
  $2 e^{-Nt^2 / (8 B L^2)}$, and Theorem 1.2 (line 211) carries
  $c_1 = c_1(B, \beta, L, \gamma) > 0$ (or $c_1(\beta, L, \gamma) > 0$ via radial projection).
- Line 555 prints $(\overline{q}, \underline{q})$ in place of $(\underline{q}, \overline{q})$.
- Line 548 takes $K \ge 10 L^2 / (\overline{q} - \underline{q})$, giving step
  $L^2 / K \le \frac{2}{5} \delta < 2\delta$ for $\delta = (\overline{q} - \underline{q})/4$.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_03511

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Lemma 5.2 (`lem:chiN`): Regularity, Sharp Concentration, and Counterexample -/

/-- Continuity of $\chi_N(\tau) = N^{-1}\mathbb{E}\langle \mathcal{A}(\mathbf{G}),
\mathcal{A}(\mathbf{G}_\tau)\rangle$ on $[0, 1]$ (Lemma 5.2, part 1). -/
theorem chiN_continuousOn {N P : ℕ} {L : ℝ≥0}
    {mA : DisorderSpace N P → EuclideanSpace ℝ (Fin N)} (hmA : LipschitzWith L mA) :
    ContinuousOn (normalizedGaussianOverlapCorr mA) (Icc (0 : ℝ) 1) :=
  continuousOn_normalizedGaussianOverlapCorr hmA

/-- Monotonicity (non-increasing property) of $\chi_N(\tau)$ on $[0, 1]$ (Lemma 5.2, part 2). -/
theorem chiN_antitoneOn {N P : ℕ} {L : ℝ≥0}
    {mA : DisorderSpace N P → EuclideanSpace ℝ (Fin N)} (hmA : LipschitzWith L mA) :
    AntitoneOn (normalizedGaussianOverlapCorr mA) (Icc (0 : ℝ) 1) :=
  antitoneOn_normalizedGaussianOverlapCorr hmA

/-- $L^2$-Lipschitz regularity of $\chi_N(\tau)$ on $[0, 1]$ (Lemma 5.2, part 3). -/
theorem chiN_lipschitzOnWith {N P : ℕ} {L : ℝ≥0}
    {mA : DisorderSpace N P → EuclideanSpace ℝ (Fin N)} (hmA : LipschitzWith L mA) :
    LipschitzOnWith (L ^ 2) (normalizedGaussianOverlapCorr mA) (Icc (0 : ℝ) 1) :=
  lipschitzOnWith_normalizedGaussianOverlapCorr hmA

/-- Sharp sub-Gaussian concentration of $N^{-1}\langle \mathcal{A}(\mathbf{G}),
\mathcal{A}(\mathbf{G}_\tau)\rangle$ around $\chi_N(\tau)$ with denominator $8 B L^2$
(corrected Lemma 5.2, part 4). -/
theorem chiN_concentration {N P : ℕ} (hN : 1 ≤ N) {L : ℝ≥0} (hL : 0 < (L : ℝ)) {B : ℝ}
    (hB : 0 < B) {mA : DisorderSpace N P → EuclideanSpace ℝ (Fin N)} (hmA : LipschitzWith L mA)
    (hbound : ∀ G : DisorderSpace N P, ‖mA G‖ ≤ Real.sqrt (B * (N : ℝ)))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    ((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))).real
        {p : DisorderSpace N P × DisorderSpace N P |
          t ≤ |(N : ℝ)⁻¹ * ⟪mA p.1, mA (gaussianCorrInterp τ p.1 p.2)⟫ -
                normalizedGaussianOverlapCorr mA τ|} ≤
      2 * Real.exp (-((N : ℝ) * t ^ 2 / (8 * B * (L : ℝ) ^ 2))) :=
  measureReal_abs_normalizedInner_sub_corr_ge_le hN hL hB hmA hbound hτ ht

/-- **Lemma 5.2 (`lem:chiN`)**: bundled regularity and corrected two-sided sub-Gaussian
concentration bound with denominator $8 B L^2$ for $\chi_N(\tau)$. -/
theorem chiN_regularity_and_concentration {N P : ℕ} (hN : 1 ≤ N) {L : ℝ≥0}
    (hL : 0 < (L : ℝ)) {B : ℝ} (hB : 0 < B)
    {mA : DisorderSpace N P → EuclideanSpace ℝ (Fin N)} (hmA : LipschitzWith L mA)
    (hbound : ∀ G : DisorderSpace N P, ‖mA G‖ ≤ Real.sqrt (B * (N : ℝ))) :
    ContinuousOn (normalizedGaussianOverlapCorr mA) (Icc (0 : ℝ) 1) ∧
    AntitoneOn (normalizedGaussianOverlapCorr mA) (Icc (0 : ℝ) 1) ∧
    LipschitzOnWith (L ^ 2) (normalizedGaussianOverlapCorr mA) (Icc (0 : ℝ) 1) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t →
      ((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))).real
          {p : DisorderSpace N P × DisorderSpace N P |
            t ≤ |(N : ℝ)⁻¹ * ⟪mA p.1, mA (gaussianCorrInterp τ p.1 p.2)⟫ -
                  normalizedGaussianOverlapCorr mA τ|} ≤
        2 * Real.exp (-((N : ℝ) * t ^ 2 / (8 * B * (L : ℝ) ^ 2)))) :=
  ⟨chiN_continuousOn hmA, chiN_antitoneOn hmA, chiN_lipschitzOnWith hmA,
    fun _ hτ _ ht ↦ chiN_concentration hN hL hB hmA hbound hτ ht⟩

/-- Concrete counterexample on `DisorderSpace N P` ($N \ge 1, P \ge 2$) violating the
$B$-omitting concentration bound $2 e^{-N t^2 / (8 L^2)}$ printed in Lemma 5.2. -/
theorem exists_disorderSpace_violating_unitScale_chiN {N P : ℕ} (hN : 1 ≤ N) (hP : 2 ≤ P) :
    ∃ mA : DisorderSpace N P → EuclideanSpace ℝ (Fin N),
      LipschitzWith 1 mA ∧
      (∀ G : DisorderSpace N P, ‖mA G‖ ≤ Real.sqrt (100 * (N : ℝ))) ∧
      2 * Real.exp (-((N : ℝ) * (8 / Real.sqrt N) ^ 2 / (8 * (1 : ℝ) ^ 2))) <
        ((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))).real
          {p : DisorderSpace N P × DisorderSpace N P |
            8 / Real.sqrt N ≤
              |(N : ℝ)⁻¹ * ⟪mA p.1, mA (gaussianCorrInterp 0 p.1 p.2)⟫ -
                normalizedGaussianOverlapCorr mA 0|} := by
  have : Nonempty (DisorderIndex N P) := nonempty_disorderIndex hN hP
  exact exists_oneLipschitz_violating_unitScale_concentration (ι := DisorderIndex N P) hN

/-- Explicit disproof of the printed $B$-omitting Lemma 5.2 inequality (`main.tex` line 527):
for every $N \ge 1$ and $P \ge 2$, the universal bound $2 e^{-N t^2 / (8 L^2)}$ fails. -/
theorem not_chiN_unitScale_concentration {N P : ℕ} (hN : 1 ≤ N) (hP : 2 ≤ P) :
    ¬ (∀ (L : ℝ≥0) (B : ℝ), 0 < (L : ℝ) → 0 < B →
      ∀ mA : DisorderSpace N P → EuclideanSpace ℝ (Fin N),
        LipschitzWith L mA →
        (∀ G : DisorderSpace N P, ‖mA G‖ ≤ Real.sqrt (B * (N : ℝ))) →
        ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t →
          ((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))).real
              {p : DisorderSpace N P × DisorderSpace N P |
                t ≤ |(N : ℝ)⁻¹ * ⟪mA p.1, mA (gaussianCorrInterp τ p.1 p.2)⟫ -
                      normalizedGaussianOverlapCorr mA τ|} ≤
            2 * Real.exp (-((N : ℝ) * t ^ 2 / (8 * (L : ℝ) ^ 2)))) := by
  intro hall
  obtain ⟨mA, hmA, hbound, hlt⟩ := exists_disorderSpace_violating_unitScale_chiN hN hP
  exact not_le_of_gt hlt (hall 1 100 one_pos (by norm_num) mA hmA hbound 0 ⟨le_rfl, zero_le_one⟩
    (8 / Real.sqrt N) (by positivity))

/-! ### Core algorithmic rarity proof and Theorem 1.2 (`thm:main2`) -/

private lemma one_sub_two_mul_le_sq {u x : ℝ} (hx : 1 - u ≤ x) : 1 - 2 * u ≤ x ^ 2 := by
  rcases le_total (1 - u) 0 with h | h
  · exact (by linarith : 1 - 2 * u ≤ 0).trans (sq_nonneg x)
  · exact (by nlinarith [sq_nonneg u] : 1 - 2 * u ≤ (1 - u) ^ 2).trans (pow_le_pow_left₀ h hx 2)

private lemma normalizedOverlapCorr_zero_gt_of_event {N P : ℕ} (hN1 : 1 ≤ N)
    {ubq δ : ℝ} (hubq1 : ubq < 1) (hδ : 0 < δ) {L : ℝ≥0}
    (S : DisorderSpace N P → Set (Fin N → Bool))
    (hS_meas : ∀ σ : Fin N → Bool, MeasurableSet {G : DisorderSpace N P | σ ∈ S G})
    {mA : DisorderSpace N P → EuclideanSpace ℝ (Fin N)} (hmA : LipschitzWith L mA)
    (hAc : (stdGaussian (DisorderSpace N P)).real
      {G : DisorderSpace N P | mA G ∈ spinVec '' S G}ᶜ ≤ δ / 2) :
    ubq - δ < normalizedGaussianOverlapCorr mA 0 := by
  let γM := stdGaussian (DisorderSpace N P)
  let A_ev : Set (DisorderSpace N P) := {G | mA G ∈ spinVec '' S G}
  have hA_meas := measurableSet_preimage_spinVec_image hS_meas hmA.continuous.measurable
  have hA_prob : 1 - δ / 2 ≤ γM.real A_ev := by
    have := probReal_add_probReal_compl (μ := γM) hA_meas; linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  rw [normalizedGaussianOverlapCorr_zero]
  have hpt (G : DisorderSpace N P) :
      A_ev.indicator (fun _ ↦ (1 : ℝ)) G ≤ (N : ℝ)⁻¹ * ‖mA G‖ ^ 2 := by
    by_cases hG : G ∈ A_ev
    · rw [Set.indicator_of_mem hG]
      obtain ⟨σ, _, hσ_eq⟩ := hG; rw [← hσ_eq, norm_spinVec_sq, inv_mul_cancel₀ hNpos.ne']
    · rw [Set.indicator_of_notMem hG]
      exact mul_nonneg (inv_nonneg.mpr hNpos.le) (sq_nonneg _)
  have hmono := integral_mono ((integrable_const (1 : ℝ)).indicator hA_meas)
    ((integrable_norm_sq_of_lipschitzWith hmA).const_mul (N : ℝ)⁻¹) hpt
  rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_one,
    integral_const_mul] at hmono
  linarith

private lemma normalizedOverlapCorr_one_lt_of_event {N P : ℕ} (hN1 : 1 ≤ N)
    {γ : ℕ → ℝ} {θ lbq c B δ : ℝ} (hlbq0 : 0 < lbq) (hB : 0 < B) (hδ : 0 < δ) {L : ℝ≥0}
    (S : DisorderSpace N P → Set (Fin N → Bool))
    (hS_meas : ∀ σ : Fin N → Bool, MeasurableSet {G : DisorderSpace N P | σ ∈ S G})
    (hS_sub : ∀ G : DisorderSpace N P, S G ⊆ energySuperLevelSet γ θ G)
    (hunp : ∀ σ₀ : Fin N → Bool, (stdGaussian (DisorderSpace N P)).real
      {G' | ∃ σ' ∈ energySuperLevelSet γ θ G', lbq ≤ pSpinOverlap σ₀ σ'} ≤
      Real.exp (-c * (N : ℝ)))
    {mA : DisorderSpace N P → EuclideanSpace ℝ (Fin N)} (hmA : LipschitzWith L mA)
    (hbound : ∀ G : DisorderSpace N P, ‖mA G‖ ≤ Real.sqrt (B * (N : ℝ)))
    (hAc_B : (stdGaussian (DisorderSpace N P)).real
      {G : DisorderSpace N P | mA G ∈ spinVec '' S G}ᶜ ≤ δ / (4 * B))
    (hB_exp : B * Real.exp (-c * (N : ℝ)) < δ / 2) :
    normalizedGaussianOverlapCorr mA 1 < lbq + δ := by
  let γM := stdGaussian (DisorderSpace N P)
  let A_ev : Set (DisorderSpace N P) := {G | mA G ∈ spinVec '' S G}
  have hA_meas := measurableSet_preimage_spinVec_image hS_meas hmA.continuous.measurable
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  rw [normalizedGaussianOverlapCorr_def, gaussianOverlapCorr_def]
  simp_rw [gaussianCorrInterp_one]; rw [← integral_const_mul]
  let R_bad : Set (DisorderSpace N P × DisorderSpace N P) :=
    {p | ∃ σ ∈ S p.1, mA p.1 = spinVec σ ∧ ∃ σ' ∈ S p.2, lbq ≤ pSpinOverlap σ σ'}
  let Bad := (Prod.fst ⁻¹' A_evᶜ) ∪ (Prod.snd ⁻¹' A_evᶜ) ∪ R_bad
  have hR_meas : MeasurableSet R_bad := by
    classical
    have heq : R_bad = ⋃ σ : Fin N → Bool,
        ({p : DisorderSpace N P × DisorderSpace N P | σ ∈ S p.1} ∩
          ((fun p : DisorderSpace N P × DisorderSpace N P ↦ mA p.1) ⁻¹' {spinVec σ}) ∩
          ⋃ σ' ∈ Finset.univ.filter (fun σ' ↦ lbq ≤ pSpinOverlap σ σ'),
            Prod.snd ⁻¹' {G' | σ' ∈ S G'}) := by
      ext ⟨G, G'⟩
      simp only [R_bad, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
      exact ⟨fun ⟨σ, h1, h2, σ', h3, h4⟩ ↦ ⟨σ, ⟨h1, h2⟩, σ', h4, h3⟩,
        fun ⟨σ, ⟨h1, h2⟩, σ', h4, h3⟩ ↦ ⟨σ, h1, h2, σ', h3, h4⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun σ ↦ (((hS_meas σ).preimage measurable_fst).inter
      ((hmA.continuous.measurable.comp measurable_fst) (MeasurableSet.singleton _))).inter
      (Finset.measurableSet_biUnion _ fun σ' _ ↦ (hS_meas σ').preimage measurable_snd)
  have hBad_meas :=
    ((measurable_fst hA_meas.compl).union (measurable_snd hA_meas.compl)).union hR_meas
  have hR_le : (γM.prod γM).real R_bad ≤ Real.exp (-c * (N : ℝ)) := by
    rw [measureReal_prod_eq_integral γM γM hR_meas,
      ← show ∫ _, Real.exp (-c * (N : ℝ)) ∂γM = Real.exp (-c * (N : ℝ)) by
        rw [integral_const, probReal_univ, one_smul]]
    refine integral_mono (integrable_of_nonneg_le_one γM
      (measurable_measure_prodMk_left hR_meas).ennreal_toReal
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)) (integrable_const _) fun G ↦ ?_
    by_cases hG : G ∈ A_ev
    · obtain ⟨σ₀, _, hσ₀_eq⟩ := hG
      have hsub : {G' | (G, G') ∈ R_bad} ⊆
          {G' | ∃ σ' ∈ energySuperLevelSet γ θ G', lbq ≤ pSpinOverlap σ₀ σ'} := by
        rintro G' ⟨σ, _, hmσ, σ', hσ', hov⟩
        have hσ_eq : σ = σ₀ := spinVec_injective N (hmσ.symm.trans hσ₀_eq.symm)
        subst hσ_eq; exact ⟨σ', hS_sub G' hσ', hov⟩
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hunp σ₀)
    · have hemp : {G' | (G, G') ∈ R_bad} = ∅ := by
        ext G'; simp only [R_bad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨σ, hσ, hmσ, -⟩; exact hG ⟨σ, hσ, hmσ.symm⟩
      rw [hemp, measureReal_empty]; exact (Real.exp_pos _).le
  have hBad_le : (γM.prod γM).real Bad ≤ 2 * γM.real A_evᶜ + Real.exp (-c * (N : ℝ)) := by
    have hfst : (γM.prod γM).real (Prod.fst ⁻¹' A_evᶜ) = γM.real A_evᶜ := by
      rw [← map_measureReal_apply measurable_fst hA_meas.compl, Measure.map_fst_prod]
      simp only [measure_univ, one_smul]; rfl
    have hsnd : (γM.prod γM).real (Prod.snd ⁻¹' A_evᶜ) = γM.real A_evᶜ := by
      rw [← map_measureReal_apply measurable_snd hA_meas.compl, Measure.map_snd_prod]
      simp only [measure_univ, one_smul]; rfl
    have hu1 := measureReal_union_le (μ := γM.prod γM)
      (Prod.fst ⁻¹' A_evᶜ ∪ Prod.snd ⁻¹' A_evᶜ) R_bad
    have hu2 := measureReal_union_le (μ := γM.prod γM) (Prod.fst ⁻¹' A_evᶜ) (Prod.snd ⁻¹' A_evᶜ)
    change (γM.prod γM).real Bad ≤ _ at hu1; linarith
  have hint_lhs : Integrable (fun p : DisorderSpace N P × DisorderSpace N P ↦
      (N : ℝ)⁻¹ * ⟪mA p.1, mA p.2⟫) (γM.prod γM) := by
    simpa only [gaussianCorrInterp_one] using
      (integrable_inner_comp_gaussianCorrInterp_of_lipschitzWith hmA 1).const_mul (N : ℝ)⁻¹
  have hint_rhs : Integrable (fun p : DisorderSpace N P × DisorderSpace N P ↦
      lbq + Bad.indicator (fun _ ↦ B) p) (γM.prod γM) :=
    (integrable_const lbq).add ((integrable_const B).indicator hBad_meas)
  have hpt (p : DisorderSpace N P × DisorderSpace N P) :
      (N : ℝ)⁻¹ * ⟪mA p.1, mA p.2⟫ ≤ lbq + Bad.indicator (fun _ ↦ B) p := by
    by_cases hp : p ∈ Bad
    · rw [Set.indicator_of_mem hp]
      have hnorm_prod : ‖mA p.1‖ * ‖mA p.2‖ ≤ B * (N : ℝ) :=
        (mul_le_mul (hbound p.1) (hbound p.2) (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq
          (Real.mul_self_sqrt (by positivity))
      have hleB : (N : ℝ)⁻¹ * ⟪mA p.1, mA p.2⟫ ≤ B :=
        (mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans hnorm_prod)
          (inv_nonneg.mpr hNpos.le)).trans_eq (by field_simp [hNpos.ne'])
      linarith [hlbq0.le]
    · rw [Set.indicator_of_notMem hp, add_zero]
      obtain ⟨σ, hσ, hσ_eq⟩ : p.1 ∈ A_ev := by by_contra hnot; exact hp (Or.inl (Or.inl hnot))
      obtain ⟨σ', hσ', hσ'_eq⟩ : p.2 ∈ A_ev := by by_contra hnot; exact hp (Or.inl (Or.inr hnot))
      rw [← hσ_eq, ← hσ'_eq, normalized_inner_spinVec_eq_overlap]
      by_contra hgt; push Not at hgt
      exact hp (Or.inr ⟨σ, hσ, hσ_eq.symm, σ', hσ', hgt.le⟩)
  have hint_bd := integral_mono hint_lhs hint_rhs hpt
  have hrhs_eq : ∫ p : DisorderSpace N P × DisorderSpace N P,
      lbq + Bad.indicator (fun _ ↦ B) p ∂(γM.prod γM) = lbq + (γM.prod γM).real Bad * B := by
    rw [integral_add (integrable_const lbq) ((integrable_const B).indicator hBad_meas),
      integral_const, probReal_univ, one_smul, integral_indicator hBad_meas, setIntegral_const,
      smul_eq_mul]
  rw [hrhs_eq] at hint_bd
  have hAc' : γM.real A_evᶜ ≤ δ / (4 * B) := hAc_B
  have h2Ac : 2 * γM.real A_evᶜ ≤ 2 * (δ / (4 * B)) :=
    mul_le_mul_of_nonneg_left hAc' zero_le_two
  have h2Bε : B * (2 * γM.real A_evᶜ) ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_left h2Ac hB.le).trans_eq (by field_simp [hB.ne']; ring)
  have hB_bad : (γM.prod γM).real Bad * B ≤
      B * (2 * γM.real A_evᶜ) + B * Real.exp (-c * (N : ℝ)) := by nlinarith [hB.le]
  linarith

private lemma exists_grid_slice_of_chiN_bounds {N P : ℕ} {L : ℝ≥0}
    {mA : DisorderSpace N P → EuclideanSpace ℝ (Fin N)} (hmA : LipschitzWith L mA)
    {lbq ubq : ℝ} (hlbq_ubq : lbq < ubq) {K : ℕ} (hK : 1 ≤ K)
    (hstep_bd : (L : ℝ) ^ 2 / (K : ℝ) ≤ (ubq - lbq) / 10)
    (hχ0_gt : ubq - (ubq - lbq) / 4 < normalizedGaussianOverlapCorr mA 0)
    (hχ1_lt : normalizedGaussianOverlapCorr mA 1 < lbq + (ubq - lbq) / 4) :
    ∃ k ∈ Finset.range K,
      normalizedGaussianOverlapCorr mA ((k : ℝ) / (K : ℝ)) ∈
        Ioo (lbq + (ubq - lbq) / 4) (ubq - (ubq - lbq) / 4) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let δ : ℝ := (ubq - lbq) / 4
  let grid : ℕ → ℝ := fun k ↦ normalizedGaussianOverlapCorr mA ((k : ℝ) / (K : ℝ))
  let badK : Finset ℕ := (Finset.range (K + 1)).filter (fun k ↦ grid k < ubq - δ)
  have hgridK : grid K = normalizedGaussianOverlapCorr mA 1 := by
    dsimp [grid]; rw [div_self hKpos.ne']
  have hK_mem : K ∈ badK := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self K), by rw [hgridK]; dsimp [δ] at *; linarith⟩
  let k := badK.min' ⟨K, hK_mem⟩
  have hk_mem := Finset.min'_mem badK ⟨K, hK_mem⟩
  have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
  have hk_lt_val : grid k < ubq - δ := (Finset.mem_filter.mp hk_mem).2
  have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have hgrid0 : grid 0 = normalizedGaussianOverlapCorr mA 0 := by simp [grid]
    rw [h0, hgrid0] at hk_lt_val; dsimp [δ] at *; linarith
  have hkm1_ge : ubq - δ ≤ grid (k - 1) := by
    by_contra hlt; push Not at hlt
    exact Nat.not_lt.mpr (Finset.min'_le badK (k - 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hlt⟩)) (Nat.sub_lt hk_pos zero_lt_one)
  have hle_τ : ((k - 1 : ℕ) : ℝ) / (K : ℝ) ≤ (k : ℝ) / (K : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) hKpos.le
  have hinc := normalizedGaussianOverlapCorr_sub_mem_Icc hmA
    (div_nonneg (Nat.cast_nonneg _) hKpos.le)
    hle_τ ((div_le_one hKpos).mpr (by exact_mod_cast hk_le))
  have hτ_diff : (k : ℝ) / (K : ℝ) - ((k - 1 : ℕ) : ℝ) / (K : ℝ) = 1 / (K : ℝ) := by
    rw [← sub_div, Nat.cast_sub hk_pos, Nat.cast_one]; ring
  have hstep_drop : grid (k - 1) - grid k ≤ (ubq - lbq) / 10 := by
    have h2 : grid (k - 1) - grid k ≤
        (L : ℝ) ^ 2 * ((k : ℝ) / (K : ℝ) - ((k - 1 : ℕ) : ℝ) / (K : ℝ)) := hinc.2
    rw [hτ_diff, mul_one_div] at h2; exact h2.trans hstep_bd
  have hk_gt_val : lbq + δ < grid k := by dsimp [δ] at *; linarith
  have hk_lt_K : k < K := lt_of_le_of_ne hk_le fun hEq ↦ by
    rw [hEq, hgridK] at hk_gt_val; dsimp [δ] at *; linarith
  exact ⟨k, Finset.mem_range.mpr hk_lt_K, hk_gt_val, hk_lt_val⟩

private lemma jensen_slice_rarity_step {N P : ℕ} (hN1 : 1 ≤ N) {L : ℝ≥0} (hL : 0 < (L : ℝ))
    {B lbq ubq c τ δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (S : DisorderSpace N P → Set (Fin N → Bool))
    (hS_meas : ∀ σ : Fin N → Bool, MeasurableSet {G : DisorderSpace N P | σ ∈ S G})
    {mA : DisorderSpace N P → EuclideanSpace ℝ (Fin N)} (hmA : LipschitzWith L mA)
    (hbound : ∀ G : DisorderSpace N P, ‖mA G‖ ≤ Real.sqrt (B * (N : ℝ)))
    (hχτ : normalizedGaussianOverlapCorr mA τ ∈ Ioo (lbq + δ) (ubq - δ)) :
    1 - Real.exp (-c * (N : ℝ) / 2) - 4 * Real.exp (-(δ ^ 2 / (8 * B * (L : ℝ) ^ 2)) * (N : ℝ)) ≤
      (stdGaussian (DisorderSpace N P)).real
        {G : DisorderSpace N P | mA G ∈ spinVec '' exceptionalSliceSetOf S lbq ubq c τ G} +
        4 * (stdGaussian (DisorderSpace N P)).real
          {G : DisorderSpace N P | mA G ∈ spinVec '' S G}ᶜ := by
  classical
  let γM := stdGaussian (DisorderSpace N P)
  let A_ev : Set (DisorderSpace N P) := {G | mA G ∈ spinVec '' S G}
  have hA_meas := measurableSet_preimage_spinVec_image hS_meas hmA.continuous.measurable
  let E_τ := exceptionalSliceSetOf S lbq ubq c τ
  let F_ev : Set (DisorderSpace N P) := {G | mA G ∈ spinVec '' E_τ G}
  have hF_meas := measurableSet_preimage_spinVec_image
    (measurableSet_mem_exceptionalSliceSetOf S hS_meas lbq ubq c τ) hmA.continuous.measurable
  let B_ev : Set (DisorderSpace N P × DisorderSpace N P) :=
    {p | |(N : ℝ)⁻¹ * ⟪mA p.1, mA (gaussianCorrInterp τ p.1 p.2)⟫ -
      normalizedGaussianOverlapCorr mA τ| < δ}
  have hB_meas : MeasurableSet B_ev := measurableSet_lt (((continuous_const.mul
    ((hmA.continuous.comp continuous_fst).inner (hmA.continuous.comp
      (continuous_gaussianCorrInterp τ)))).sub continuous_const).abs.measurable) measurable_const
  let GoodSnd : Set (DisorderSpace N P × DisorderSpace N P) :=
    {p | gaussianCorrInterp τ p.1 p.2 ∈ A_ev ∧ p ∈ B_ev}
  have hGoodSnd_meas := ((measurable_gaussianCorrInterp τ) hA_meas).inter hB_meas
  let pG : DisorderSpace N P → ℝ := fun G ↦ γM.real {G' | (G, G') ∈ GoodSnd}
  have hpG_cond (G : DisorderSpace N P) (hG_A : G ∈ A_ev) (hG_notF : G ∉ F_ev) :
      pG G ≤ Real.exp (-c * (N : ℝ) / 2) := by
    obtain ⟨σ₀, hσ₀, hσ₀_eq⟩ := hG_A
    have hσ₀_notE : σ₀ ∉ E_τ G := fun hmem ↦ hG_notF ⟨σ₀, hmem, hσ₀_eq⟩
    rw [mem_exceptionalSliceSetOf_iff, not_and_or] at hσ₀_notE
    rcases hσ₀_notE with hnotS | hlt_p
    · exact absurd hσ₀ hnotS
    · have hsub : {G' | (G, G') ∈ GoodSnd} ⊆
          {G' | ∃ σ' ∈ S (gaussianCorrInterp τ G G'), pSpinOverlap σ₀ σ' ∈ Ioo lbq ubq} := by
        rintro G' ⟨⟨σ', hσ', hσ'_eq⟩, hB_p⟩
        rw [Set.mem_ofPred_eq, ← hσ₀_eq, ← hσ'_eq, normalized_inner_spinVec_eq_overlap] at hB_p
        exact ⟨σ', hσ', by linarith [(abs_lt.mp hB_p).1, hχτ.1],
          by linarith [(abs_lt.mp hB_p).2, hχτ.2]⟩
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans (not_le.mp hlt_p).le
  let g : DisorderSpace N P → ℝ := fun G ↦ if G ∈ A_ev then pG G else 0
  have hg_meas : Measurable g :=
    Measurable.ite (p := fun G ↦ G ∈ A_ev) hA_meas
      (measurable_measure_prodMk_left (ν := γM) hGoodSnd_meas).ennreal_toReal
      measurable_const
  have hg_bdd (G : DisorderSpace N P) : |g G| ≤ 1 := by
    by_cases hG : G ∈ A_ev
    · simp only [g, hG, ↓reduceIte]; rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    · simp [g, hG]
  have hsq_le := sq_integral_le_integral_sq_of_bounded γM hg_meas hg_bdd
  have hg2_int : Integrable (fun G ↦ (g G) ^ 2) γM :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable 1 (ae_of_all γM fun G ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hg_bdd G))
  have hpt_sq (G : DisorderSpace N P) :
      (g G) ^ 2 ≤ Real.exp (-c * (N : ℝ) / 2) + F_ev.indicator (fun _ ↦ (1 : ℝ)) G := by
    by_cases hGA : G ∈ A_ev
    · by_cases hGF : G ∈ F_ev
      · rw [Set.indicator_of_mem hGF]
        have hg_sq1 : (g G) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hg_bdd G)
        linarith [(Real.exp_pos (-c * (N : ℝ) / 2)).le]
      · rw [Set.indicator_of_notMem hGF, add_zero]
        have hp_sq : (g G) ^ 2 ≤ g G := by
          simp only [g, hGA, ↓reduceIte]
          nlinarith [measureReal_nonneg (μ := γM) (s := {G' | (G, G') ∈ GoodSnd}),
            measureReal_le_one (μ := γM) (s := {G' | (G, G') ∈ GoodSnd})]
        exact hp_sq.trans (by simpa [g, hGA] using hpG_cond G hGA hGF)
    · simp only [g, hGA, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact add_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) G)
  have hupper : (∫ G, g G ∂γM) ^ 2 ≤ Real.exp (-c * (N : ℝ) / 2) + γM.real F_ev := by
    have h1 := hsq_le.trans (integral_mono hg2_int
      ((integrable_const _).add ((integrable_const (1 : ℝ)).indicator hF_meas)) hpt_sq)
    have hadd :
        ∫ G, (Real.exp (-c * (N : ℝ) / 2) + F_ev.indicator (fun _ ↦ (1 : ℝ)) G) ∂γM =
          Real.exp (-c * (N : ℝ) / 2) + γM.real F_ev := by
      rw [integral_add (integrable_const _) ((integrable_const (1 : ℝ)).indicator hF_meas),
        integral_const, probReal_univ, one_smul, integral_indicator hF_meas, setIntegral_const,
        smul_eq_mul, mul_one]
    exact h1.trans_eq hadd
  let GoodAll := (Prod.fst ⁻¹' A_ev) ∩ GoodSnd
  have hGoodAll_meas := (measurable_fst hA_meas).inter hGoodSnd_meas
  have hm_eq : ∫ G, g G ∂γM = (γM.prod γM).real GoodAll := by
    rw [measureReal_prod_eq_integral γM γM (s := GoodAll) hGoodAll_meas]
    refine integral_congr_ae (ae_of_all _ fun G ↦ ?_)
    by_cases hG : G ∈ A_ev
    · simp only [g, hG, ↓reduceIte, pG]
      rw [show {G' | (G, G') ∈ GoodSnd} = {G' | (G, G') ∈ GoodAll} by ext G'; simp [GoodAll, hG]]
    · simp only [g, hG, ↓reduceIte]
      rw [show {G' | (G, G') ∈ GoodAll} = ∅ by ext G'; simp [GoodAll, hG], measureReal_empty]
  have hGoodAll_lb : 1 - (2 * γM.real A_evᶜ + (γM.prod γM).real B_evᶜ) ≤
      (γM.prod γM).real GoodAll := by
    have hcomp_eq : GoodAllᶜ = (Prod.fst ⁻¹' A_evᶜ) ∪
        ((fun p : DisorderSpace N P × DisorderSpace N P ↦ gaussianCorrInterp τ p.1 p.2) ⁻¹'
          A_evᶜ) ∪ B_evᶜ := by
      ext p; simp only [GoodAll, GoodSnd, Set.mem_compl_iff, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union, not_and]; tauto
    have hcompl : (γM.prod γM).real GoodAll + (γM.prod γM).real GoodAllᶜ = 1 :=
      probReal_add_probReal_compl (μ := γM.prod γM) hGoodAll_meas
    have hfst : (γM.prod γM).real (Prod.fst ⁻¹' A_evᶜ) = γM.real A_evᶜ := by
      rw [← map_measureReal_apply measurable_fst hA_meas.compl, Measure.map_fst_prod]
      simp only [measure_univ, one_smul]; rfl
    have hmp_interp : (γM.prod γM).real ((fun p : DisorderSpace N P × DisorderSpace N P ↦
        gaussianCorrInterp τ p.1 p.2) ⁻¹' A_evᶜ) = γM.real A_evᶜ := by
      rw [← map_measureReal_apply (measurable_gaussianCorrInterp τ) hA_meas.compl,
        map_gaussianCorrInterp_stdGaussian hτ]
    have hbu1 : (γM.prod γM).real GoodAllᶜ ≤ (γM.prod γM).real (Prod.fst ⁻¹' A_evᶜ ∪
        (fun p : DisorderSpace N P × DisorderSpace N P ↦ gaussianCorrInterp τ p.1 p.2) ⁻¹'
          A_evᶜ) + (γM.prod γM).real B_evᶜ := by rw [hcomp_eq]; exact measureReal_union_le _ _
    have hbu2 := measureReal_union_le (μ := γM.prod γM) (Prod.fst ⁻¹' A_evᶜ)
      ((fun p : DisorderSpace N P × DisorderSpace N P ↦ gaussianCorrInterp τ p.1 p.2) ⁻¹' A_evᶜ)
    linarith
  have hjensen_lin := one_sub_two_mul_le_sq hGoodAll_lb
  rw [← hm_eq] at hjensen_lin
  have hB_conc : (γM.prod γM).real B_evᶜ ≤
      2 * Real.exp (-(δ ^ 2 / (8 * B * (L : ℝ) ^ 2)) * (N : ℝ)) := by
    rw [show B_evᶜ = {p | δ ≤ |(N : ℝ)⁻¹ * ⟪mA p.1, mA (gaussianCorrInterp τ p.1 p.2)⟫ -
      normalizedGaussianOverlapCorr mA τ|} by ext p; simp [B_ev]]
    exact (chiN_concentration hN1 hL hB hmA hbound hτ hδ.le).trans_eq (by congr 2; ring)
  linarith

private lemma algo_rarity_of_softOGP_family {P : ℕ} (γ : ℕ → ℝ) (θ c lbq ubq L : ℝ)
    (hc : 0 < c) (hlbq0 : 0 < lbq) (hlbq_ubq : lbq < ubq) (hubq1 : ubq < 1) (hL : 0 < L)
    {N₀_ogp : ℕ} (hN₀_ogp : 1 ≤ N₀_ogp)
    (hunp_bd : ∀ N : ℕ, N₀_ogp ≤ N → ∀ σ₀ : Fin N → Bool,
      (stdGaussian (DisorderSpace N P)).real
        {G' | ∃ σ' ∈ energySuperLevelSet γ θ G', lbq ≤ pSpinOverlap σ₀ σ'} ≤
        Real.exp (-c * (N : ℝ)))
    {B : ℝ} (hB : 0 < B) :
    let K : ℕ := Nat.ceil (10 * L ^ 2 / (ubq - lbq)) + 1
    let δ : ℝ := (ubq - lbq) / 4
    let ε₀ : ℝ := min (δ / 2) (δ / (4 * B))
    ∃ c₁ > 0, ∃ N₁ : ℕ, N₀_ogp ≤ N₁ ∧ 1 ≤ N₁ ∧
      ∀ (S : (N : ℕ) → DisorderSpace N P → Set (Fin N → Bool)),
        (∀ N : ℕ, ∀ σ : Fin N → Bool, MeasurableSet {G : DisorderSpace N P | σ ∈ S N G}) →
        (∀ N : ℕ, 1 ≤ N → ∀ G : DisorderSpace N P, S N G ⊆ energySuperLevelSet γ θ G) →
        ∀ N : ℕ, N₁ ≤ N → ∀ mA : DisorderSpace N P → EuclideanSpace ℝ (Fin N),
          LipschitzWith ⟨L, hL.le⟩ mA →
          (∀ G : DisorderSpace N P, ‖mA G‖ ≤ Real.sqrt (B * (N : ℝ))) →
          (stdGaussian (DisorderSpace N P)).real {G | mA G ∉ spinVec '' S N G} ≤ ε₀ →
          1 - Real.exp (-c₁ * (N : ℝ)) ≤
            (stdGaussian (DisorderSpace N P)).real
              {G | mA G ∈ spinVec '' exceptionalSetOf (S N) lbq ubq c K G} +
              4 * (stdGaussian (DisorderSpace N P)).real {G | mA G ∉ spinVec '' S N G} := by
  intro K δ ε₀
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hK1 : 1 ≤ K := by dsimp [K]; omega
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hstep_bd : L ^ 2 / (K : ℝ) ≤ (ubq - lbq) / 10 := by
    have hceil_le : 10 * L ^ 2 / (ubq - lbq) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp [K]; push_cast; linarith)
    rw [div_le_div_iff₀ hKpos (by norm_num : (0 : ℝ) < 10)]
    have hmul := (div_le_iff₀ (sub_pos.mpr hlbq_ubq)).mp hceil_le; linarith
  set c_conc : ℝ := δ ^ 2 / (8 * B * L ^ 2)
  have hc_conc : 0 < c_conc := by positivity
  set c₁ : ℝ := min (c / 4) (c_conc / 2)
  have hc₁_le : c₁ ≤ min ((c / 2) / 2) (c_conc / 2) :=
    le_min ((min_le_left _ _).trans (by linarith)) (min_le_right _ _)
  have htail_lim : Tendsto (fun N : ℕ ↦ B * Real.exp (-c * (N : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := B)).mul (Real.tendsto_exp_atBot.comp
      (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hc) tendsto_natCast_atTop_atTop))
  obtain ⟨N_B, hN_B⟩ := eventually_atTop.mp (htail_lim.eventually (gt_mem_nhds (half_pos hδ)))
  obtain ⟨N_c, _, hN_c⟩ := eventually_two_exp_absorb (a := c / 2) (b := c_conc) (c := c₁)
    (half_pos hc) hc_conc hc₁_le (A := 1) (B := 4) zero_le_one (by norm_num)
  refine ⟨c₁, lt_min (by positivity) (half_pos hc_conc), max N₀_ogp (max N_B N_c),
    le_max_left _ _, hN₀_ogp.trans (le_max_left _ _),
    fun S hS_meas hS_sub N hN mA hmA hbound hmA_fail ↦ ?_⟩
  have hN_ogp : N₀_ogp ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := hN₀_ogp.trans hN_ogp
  have hAc_compl : (stdGaussian (DisorderSpace N P)).real
      {G : DisorderSpace N P | mA G ∈ spinVec '' S N G}ᶜ ≤ ε₀ := hmA_fail
  have hχ0_gt := normalizedOverlapCorr_zero_gt_of_event hN1 hubq1 hδ (S N) (hS_meas N) hmA
    (hAc_compl.trans (min_le_left _ _))
  have hχ1_lt := normalizedOverlapCorr_one_lt_of_event hN1 hlbq0 hB hδ (S N) (hS_meas N)
    (hS_sub N hN1) (hunp_bd N hN_ogp) hmA hbound (hAc_compl.trans (min_le_right _ _))
    (hN_B N ((le_max_left _ _).trans ((le_max_right _ _).trans hN)))
  obtain ⟨k, hk_range, hχτ⟩ := exists_grid_slice_of_chiN_bounds hmA hlbq_ubq hK1 hstep_bd hχ0_gt
    hχ1_lt
  have hτ_mem : (k : ℝ) / (K : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg k) hKpos.le,
    (div_le_one hKpos).mpr (by exact_mod_cast (Finset.mem_range.mp hk_range).le)⟩
  have hstep := jensen_slice_rarity_step (c := c) hN1
    (show (0 : ℝ) < ((⟨L, hL.le⟩ : ℝ≥0) : ℝ) from hL)
    hB hδ hτ_mem (S N) (hS_meas N) hmA hbound hχτ
  have hF_sub :
      {G | mA G ∈ spinVec '' exceptionalSliceSetOf (S N) lbq ubq c ((k : ℝ) / (K : ℝ)) G} ⊆
        {G | mA G ∈ spinVec '' exceptionalSetOf (S N) lbq ubq c K G} := by
    rintro G ⟨σ, hσ, hσ_eq⟩; exact ⟨σ, mem_exceptionalSetOf_iff.mpr ⟨k, hk_range, hσ⟩, hσ_eq⟩
  have hF_le : (stdGaussian (DisorderSpace N P)).real
      {G : DisorderSpace N P |
        mA G ∈ spinVec '' exceptionalSliceSetOf (S N) lbq ubq c ((k : ℝ) / (K : ℝ)) G} ≤
      (stdGaussian (DisorderSpace N P)).real
        {G | mA G ∈ spinVec '' exceptionalSetOf (S N) lbq ubq c K G} :=
    measureReal_mono (μ := stdGaussian (DisorderSpace N P)) hF_sub (measure_ne_top _ _)
  have hexp_le := hN_c N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  rw [one_mul, show -(c / 2) * (N : ℝ) = -c * (N : ℝ) / 2 by ring] at hexp_le
  have hstep' : 1 - Real.exp (-c * (N : ℝ) / 2) - 4 * Real.exp (-c_conc * (N : ℝ)) ≤
      (stdGaussian (DisorderSpace N P)).real
        {G : DisorderSpace N P |
          mA G ∈ spinVec '' exceptionalSliceSetOf (S N) lbq ubq c ((k : ℝ) / (K : ℝ)) G} +
      4 * (stdGaussian (DisorderSpace N P)).real {G | mA G ∉ spinVec '' S N G} := hstep
  exact (by linarith :
    1 - Real.exp (-c₁ * (N : ℝ)) ≤
      1 - Real.exp (-c * (N : ℝ) / 2) - 4 * Real.exp (-c_conc * (N : ℝ))).trans
    (hstep'.trans (add_le_add hF_le le_rfl))

private lemma mem_spinVec_image_radialProj_iff {N : ℕ} (hN : 1 ≤ N)
    (S : Set (Fin N → Bool)) (x : EuclideanSpace ℝ (Fin N)) :
    radialProj (2 * Real.sqrt N) x ∈ spinVec '' S ↔ x ∈ spinVec '' S := by
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hR_nn : 0 ≤ 2 * Real.sqrt N := by positivity
  constructor
  · rintro ⟨σ, hσ, hEq⟩
    by_cases hx : ‖x‖ ≤ 2 * Real.sqrt N
    · rw [radialProj_eq_self hx] at hEq
      exact ⟨σ, hσ, hEq⟩
    · have hnorm_lhs : ‖radialProj (2 * Real.sqrt N) x‖ = 2 * Real.sqrt N := by
        have hx_gt : 2 * Real.sqrt N < ‖x‖ := lt_of_not_ge hx
        have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR_nn hx_gt
        rw [radialProj_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx, norm_smul,
          Real.norm_of_nonneg (div_nonneg hR_nn hx_pos.le), div_mul_cancel₀ _ hx_pos.ne']
      have hnorm_eq : ‖radialProj (2 * Real.sqrt N) x‖ = ‖spinVec σ‖ := congrArg norm hEq.symm
      rw [hnorm_lhs, norm_spinVec] at hnorm_eq
      linarith
  · rintro ⟨σ, hσ, rfl⟩
    rw [radialProj_eq_self (by rw [norm_spinVec]; linarith)]
    exact ⟨σ, hσ, rfl⟩

/-- Unbounded radial-projection generalization of Theorem 1.2 (`thm:main2`): removes the
norm-bound assumption $\sup_{\mathbf{G}} \|\mathcal{A}(\mathbf{G})\| \le \sqrt{B N}$ and
yields $\varepsilon = \varepsilon(\beta, \gamma)$, $\varepsilon_0 = \varepsilon_0(\beta, \gamma)$
(independent of $L, B, \beta'$), and $c_0, c_1 = c_0, c_1(\beta, L, \gamma) > 0$ (independent of
$B, \beta'$), with an explicitly measurable exceptional subset
$E(\mathbf{G}) \subseteq S_{\beta'}(\mathbf{G})$. -/
theorem rare_solutions_of_lipschitz_algorithm_unbounded {P : ℕ} {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β : ℝ} (hβ_lo : upperDynThreshold γ < β)
    (hβ_hi : β < criticalInvTemp P γ) :
    ∃ ε ∈ Ioo (0 : ℝ) (1 / 2), ∃ ε₀ > 0,
      ∀ (L : ℝ) (hL : 0 < L),
        ∃ c₀ > 0, ∃ c₁ > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧
          ∀ β' ∈ Icc ((1 - ε) * β) β,
            ∃ E : (N : ℕ) → DisorderSpace N P → Set (Fin N → Bool),
              (∀ N : ℕ, ∀ σ : Fin N → Bool,
                MeasurableSet {G : DisorderSpace N P | σ ∈ E N G}) ∧
              (∀ N : ℕ, ∀ G : DisorderSpace N P, E N G ⊆ energySuperLevelSet γ β' G) ∧
              (∀ N : ℕ, N₀ ≤ N →
                ∫ G : DisorderSpace N P,
                  (gibbsMeasure γ β G).real (E N G) ∂stdGaussian (DisorderSpace N P) ≤
                  Real.exp (-c₀ * (N : ℝ))) ∧
              (∀ N : ℕ, N₀ ≤ N →
                ∀ mA : DisorderSpace N P → EuclideanSpace ℝ (Fin N),
                  LipschitzWith ⟨L, hL.le⟩ mA →
                  (stdGaussian (DisorderSpace N P)).real
                      {G : DisorderSpace N P |
                        mA G ∉ spinVec '' energySuperLevelSet γ β G} ≤ ε₀ →
                    1 - Real.exp (-c₁ * (N : ℝ)) ≤
                      (stdGaussian (DisorderSpace N P)).real
                        {G : DisorderSpace N P | mA G ∈ spinVec '' E N G} +
                        4 * (stdGaussian (DisorderSpace N P)).real
                          {G : DisorderSpace N P |
                            mA G ∉ spinVec '' energySuperLevelSet γ β' G}) := by
  obtain ⟨ε, hε0, hε1, c, hc, lbq, ubq, hlbq0, hlbq_ubq, hubq1, N₀_ogp, hN₀_ogp,
    hτ_bd, hunp_bd⟩ := soft_ogp_general hγ hβ_lo hβ_hi
  have hβ_pos : 0 < β := (upperDynThreshold_nonneg hγ).trans_lt hβ_lo
  set δ : ℝ := (ubq - lbq) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set ε₀ : ℝ := min (δ / 2) (δ / (4 * 4))
  refine ⟨ε, ⟨hε0, hε1⟩, ε₀, lt_min (half_pos hδ) (div_pos hδ (by norm_num)), fun L hL ↦ ?_⟩
  set K : ℕ := Nat.ceil (10 * L ^ 2 / (ubq - lbq)) + 1
  obtain ⟨N_abs, _, hN_abs⟩ := exists_exponential_absorb_const hc (K : ℝ)
  obtain ⟨c₁, hc₁, N₁, hN₀_le_N₁, _, hcore⟩ := algo_rarity_of_softOGP_family γ ((1 - ε) * β)
    c lbq ubq L hc hlbq0 hlbq_ubq hubq1 hL hN₀_ogp
    (fun N hN σ₀ ↦ hunp_bd N hN ((1 - ε) * β) ⟨le_rfl, by nlinarith⟩ σ₀)
    (B := 4) (by norm_num)
  set N₀ : ℕ := max (max N₀_ogp N_abs) N₁
  have hN₀_1 : 1 ≤ N₀ := hN₀_ogp.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨c / 4, by positivity, c₁, hc₁, N₀, hN₀_1, fun β' hβ' ↦ ?_⟩
  let E : (N : ℕ) → DisorderSpace N P → Set (Fin N → Bool) :=
    fun N G ↦ exceptionalSet γ β' lbq ubq c K G
  have hE_eq_G (N : ℕ) : (fun G : DisorderSpace N P ↦ E N G) =
      fun G ↦ exceptionalSetOf (fun G ↦ energySuperLevelSet γ β' G) lbq ubq c K G := by
    funext G; ext σ
    simp only [E, mem_exceptionalSet_iff, mem_exceptionalSliceSet_iff, mem_exceptionalSetOf_iff,
      mem_exceptionalSliceSetOf_iff]
  have hE_meas (N : ℕ) (σ : Fin N → Bool) :
      MeasurableSet {G : DisorderSpace N P | σ ∈ E N G} := by
    have h := measurableSet_mem_exceptionalSetOf (P := P)
      (energySuperLevelSet γ β') (measurableSet_mem_energySuperLevelSet γ β') lbq ubq c K σ
    simpa only [← hE_eq_G N] using h
  refine ⟨E, hE_meas, fun N G ↦ exceptionalSet_subset_energySuperLevelSet γ β' lbq ubq c K G,
    fun N hN ↦ ?_, fun N hN mA hmA hmA_β ↦ ?_⟩
  · have hN_ogp : N₀_ogp ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
    have hN_abs_le : N_abs ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
    exact (expected_gibbsMeasure_exceptionalSet_le hγ hβ' K fun τ hτ ↦
      hτ_bd τ hτ N hN_ogp).trans (hN_abs N hN_abs_le)
  · have hN1 : 1 ≤ N := hN₀_1.trans hN
    have hR_nn : 0 ≤ 2 * Real.sqrt N := by positivity
    let mA' : DisorderSpace N P → EuclideanSpace ℝ (Fin N) :=
      radialProj (2 * Real.sqrt N) ∘ mA
    have hmA'_lip : LipschitzWith ⟨L, hL.le⟩ mA' := by
      rw [← one_mul (⟨L, hL.le⟩ : ℝ≥0)]
      exact (lipschitzWith_one_radialProj hR_nn).comp hmA
    have hmA'_bd : ∀ G : DisorderSpace N P, ‖mA' G‖ ≤ Real.sqrt (4 * (N : ℝ)) := fun G ↦ by
      have h4 : Real.sqrt (4 * (N : ℝ)) = 2 * Real.sqrt N := by
        rw [show (4 : ℝ) * (N : ℝ) = (2 : ℝ) ^ 2 * (N : ℝ) by norm_num,
          Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
      exact h4 ▸ norm_radialProj_le hR_nn (mA G)
    have hsub_fail : {G | mA' G ∉ spinVec '' energySuperLevelSet γ β' G} ⊆
        {G | mA G ∉ spinVec '' energySuperLevelSet γ β G} := by
      intro G hnot ⟨σ, hσ, hσ_eq⟩
      exact hnot ((mem_spinVec_image_radialProj_iff hN1 _ (mA G)).mpr
        ⟨σ, energySuperLevelSet_anti hγ.covSeries_one_pos.le hβ'.2 G hσ, hσ_eq⟩)
    have hE_eq : {G : DisorderSpace N P | mA' G ∈ spinVec '' E N G} =
        {G : DisorderSpace N P | mA G ∈ spinVec '' E N G} := by
      ext G; simp [mA', mem_spinVec_image_radialProj_iff hN1]
    have hSβ'_eq : {G : DisorderSpace N P | mA' G ∉ spinVec '' energySuperLevelSet γ β' G} =
        {G : DisorderSpace N P | mA G ∉ spinVec '' energySuperLevelSet γ β' G} := by
      ext G; simp [mA', mem_spinVec_image_radialProj_iff hN1]
    rw [← hE_eq, ← hSβ'_eq]
    have hres := hcore (fun N G ↦ energySuperLevelSet γ β' G)
      (fun N σ ↦ measurableSet_mem_energySuperLevelSet γ β' σ)
      (fun N _ G ↦ energySuperLevelSet_anti hγ.covSeries_one_pos.le hβ'.1 G)
      N ((le_max_right _ _).trans hN) mA' hmA'_lip hmA'_bd
      ((measureReal_mono hsub_fail (measure_ne_top _ _)).trans hmA_β)
    simpa only [hE_eq_G N] using hres

/-- **Theorem 1.2 (`thm:main2`)**: for any nontrivial finite-degree mixture $\gamma$ and
$\beta \in (\bar{\beta}_d, \beta_c)$, there exist $\varepsilon = \varepsilon(\beta, \gamma)
\in (0, 1/2)$ and $\varepsilon_0 = \varepsilon_0(\beta, \gamma) > 0$ such that for every $L > 0$,
there exist $c_0 = c_0(\beta, L, \gamma) > 0$, $c_1 = c_1(\beta, L, \gamma) > 0$, and $N_0 \ge 1$
such that for every $\beta' \in [(1 - \varepsilon)\beta, \beta]$, there exists a measurable subset
$E(\mathbf{G}) \subseteq S_{\beta'}(\mathbf{G})$ (independent of $B$ and $\mathcal{A}$) with
$\mathbb{E}\mu_{\beta, \mathbf{G}}(E(\mathbf{G})) \le e^{-c_0 N}$ for $N \ge N_0$, and for every
$B > 0$, $N \ge N_0$, and $L$-Lipschitz $\mathcal{A}$ with
$\|\mathcal{A}(\mathbf{G})\| \le \sqrt{BN}$ and
$\mathbb{P}(\mathcal{A}(\mathbf{G}) \notin S_\beta(\mathbf{G})) \le \varepsilon_0$,
$\mathbb{P}(\mathcal{A}(\mathbf{G}) \in E(\mathbf{G})) +
4\mathbb{P}(\mathcal{A}(\mathbf{G}) \notin S_{\beta'}(\mathbf{G})) \ge 1 - e^{-c_1 N}$. -/
theorem rare_solutions_of_lipschitz_algorithm {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    {β : ℝ} (hβ_lo : upperDynThreshold γ < β) (hβ_hi : β < criticalInvTemp P γ) :
    ∃ ε ∈ Ioo (0 : ℝ) (1 / 2), ∃ ε₀ > 0,
      ∀ (L : ℝ) (hL : 0 < L),
        ∃ c₀ > 0, ∃ c₁ > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧
          ∀ β' ∈ Icc ((1 - ε) * β) β,
            ∃ E : (N : ℕ) → DisorderSpace N P → Set (Fin N → Bool),
              (∀ N : ℕ, ∀ σ : Fin N → Bool,
                MeasurableSet {G : DisorderSpace N P | σ ∈ E N G}) ∧
              (∀ N : ℕ, ∀ G : DisorderSpace N P, E N G ⊆ energySuperLevelSet γ β' G) ∧
              (∀ N : ℕ, N₀ ≤ N →
                ∫ G : DisorderSpace N P,
                  (gibbsMeasure γ β G).real (E N G) ∂stdGaussian (DisorderSpace N P) ≤
                  Real.exp (-c₀ * (N : ℝ))) ∧
              (∀ B : ℝ, 0 < B →
                ∀ N : ℕ, N₀ ≤ N →
                  ∀ mA : DisorderSpace N P → EuclideanSpace ℝ (Fin N),
                    LipschitzWith ⟨L, hL.le⟩ mA →
                    (∀ G : DisorderSpace N P, ‖mA G‖ ≤ Real.sqrt (B * (N : ℝ))) →
                    (stdGaussian (DisorderSpace N P)).real
                        {G : DisorderSpace N P |
                          mA G ∉ spinVec '' energySuperLevelSet γ β G} ≤ ε₀ →
                      1 - Real.exp (-c₁ * (N : ℝ)) ≤
                        (stdGaussian (DisorderSpace N P)).real
                          {G : DisorderSpace N P | mA G ∈ spinVec '' E N G} +
                          4 * (stdGaussian (DisorderSpace N P)).real
                            {G : DisorderSpace N P |
                              mA G ∉ spinVec '' energySuperLevelSet γ β' G}) := by
  obtain ⟨ε, hε, ε₀, hε₀, hmain⟩ := rare_solutions_of_lipschitz_algorithm_unbounded hγ hβ_lo hβ_hi
  refine ⟨ε, hε, ε₀, hε₀, fun L hL ↦ ?_⟩
  obtain ⟨c₀, hc₀, c₁, hc₁, N₀, hN₀, hβ'_all⟩ := hmain L hL
  refine ⟨c₀, hc₀, c₁, hc₁, N₀, hN₀, fun β' hβ' ↦ ?_⟩
  obtain ⟨E, hE_meas, hE_sub, hE_exp, hE_alg⟩ := hβ'_all β' hβ'
  exact ⟨E, hE_meas, hE_sub, hE_exp, fun _ _ N hN mA hmA _ hmA_fail ↦
    hE_alg N hN mA hmA hmA_fail⟩

/-! ### Remark 1.3: Gibbs-vs-uniform comparison and near-level-set rarity -/

/-- Exact energy-band characterization of $S_{\beta, \varepsilon}(\mathbf{G})$ for $N \ge 1$ and
$\beta > 0$: $\sigma \in S_{\beta, \varepsilon}(\mathbf{G}) \iff (1-\varepsilon)\beta\xi(1)N \le
H_N(\sigma; \mathbf{G}) \le (1+\varepsilon)\beta\xi(1)N$. -/
theorem mem_energyNearLevelSet_iff_bounds {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β ε : ℝ} (hβ : 0 < β) {G : DisorderSpace N P}
    {σ : Fin N → Bool} :
    σ ∈ energyNearLevelSet γ β ε G ↔
      (1 - ε) * β * pSpinCovSeries γ 1 * (N : ℝ) ≤ hamiltonian γ G σ ∧
        hamiltonian γ G σ ≤ (1 + ε) * β * pSpinCovSeries γ 1 * (N : ℝ) := by
  have hden : 0 < (N : ℝ) * pSpinCovSeries γ 1 * β :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hN) hγ.covSeries_one_pos) hβ
  rw [mem_energyNearLevelSet_iff, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := (le_div_iff₀ hden).mp (by linarith :
      1 - ε ≤ hamiltonian γ G σ / ((N : ℝ) * pSpinCovSeries γ 1 * β))
    have h2' := (div_le_iff₀ hden).mp (by linarith :
      hamiltonian γ G σ / ((N : ℝ) * pSpinCovSeries γ 1 * β) ≤ 1 + ε)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have h1' := (le_div_iff₀ hden).mpr (by linarith :
      (1 - ε) * ((N : ℝ) * pSpinCovSeries γ 1 * β) ≤ hamiltonian γ G σ)
    have h2' := (div_le_iff₀ hden).mpr (by linarith :
      hamiltonian γ G σ ≤ (1 + ε) * ((N : ℝ) * pSpinCovSeries γ 1 * β))
    exact ⟨by linarith, by linarith⟩

/-- Inclusion $S_{\beta, \varepsilon_1}(\mathbf{G}) \subseteq
S_{(1-\varepsilon_2)\beta}(\mathbf{G})$ whenever $N \ge 1$, $\beta > 0$, and
$\varepsilon_1 \le \varepsilon_2$. -/
theorem energyNearLevelSet_subset_energySuperLevelSet {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β ε₁ ε₂ : ℝ} (hβ : 0 < β) (hε : ε₁ ≤ ε₂)
    (G : DisorderSpace N P) :
    energyNearLevelSet γ β ε₁ G ⊆ energySuperLevelSet γ ((1 - ε₂) * β) G := by
  intro σ hσ; rw [mem_energyNearLevelSet_iff_bounds hN hγ hβ] at hσ
  rw [mem_energySuperLevelSet_iff]
  have hnonneg : 0 ≤ β * pSpinCovSeries γ 1 * (N : ℝ) :=
    mul_nonneg (mul_nonneg hβ.le hγ.covSeries_one_pos.le) (Nat.cast_nonneg N)
  linarith [hσ.1, mul_le_mul_of_nonneg_right (by linarith : 1 - ε₂ ≤ 1 - ε₁) hnonneg]

private lemma ratio_mul_le_of_weighted_bounds {cE cS mE mS lo hi Z : ℝ}
    (hZ : 0 < Z) (hlo : 0 < lo) (hhi : 0 < hi)
    (hcE_nn : 0 ≤ cE) (hcE_le : cE ≤ cS) (hmE_nn : 0 ≤ mE) (hmS_nn : 0 ≤ mS)
    (hE_lo : cE * lo ≤ mE * Z) (hE_hi : mE * Z ≤ cE * hi)
    (hS_lo : cS * lo ≤ mS * Z) (hS_hi : mS * Z ≤ cS * hi) :
    (cE / cS) * mS ≤ (hi / lo) * mE ∧ mE ≤ (hi / lo) * (cE / cS) * mS := by
  rcases eq_or_lt_of_le (hcE_nn.trans hcE_le) with hS0 | hSpos
  · have hcE0 : cE = 0 := le_antisymm (hcE_le.trans hS0.symm.le) hcE_nn
    have hmE0 : mE = 0 := le_antisymm (nonpos_of_mul_nonpos_left
      (by rwa [hcE0, zero_mul] at hE_hi) hZ) hmE_nn
    rw [hmE0, hcE0, ← hS0]; simp
  · have hpos : 0 < lo * Z := mul_pos hlo hZ
    have h1 := le_of_mul_le_mul_right (show cE * mS * (lo * Z) ≤ cS * (hi / lo) * mE * (lo * Z) by
      calc cE * mS * (lo * Z) = (cE * lo) * (mS * Z) := by ring
        _ ≤ (mE * Z) * (cS * hi) :=
          mul_le_mul hE_lo hS_hi (mul_nonneg hmS_nn hZ.le) (mul_nonneg hmE_nn hZ.le)
        _ = cS * (hi / lo) * mE * (lo * Z) := by field_simp [hlo.ne']) hpos
    have h2 := le_of_mul_le_mul_right (show mE * cS * (lo * Z) ≤ (hi / lo) * cE * mS * (lo * Z) by
      calc mE * cS * (lo * Z) = (mE * Z) * (cS * lo) := by ring
        _ ≤ (cE * hi) * (mS * Z) :=
          mul_le_mul hE_hi hS_lo (mul_nonneg (hcE_nn.trans hcE_le) hlo.le)
            (mul_nonneg hcE_nn hhi.le)
        _ = (hi / lo) * cE * mS * (lo * Z) := by field_simp [hlo.ne']) hpos
    refine ⟨?_, ?_⟩
    · calc (cE / cS) * mS = (cE * mS) / cS := by ring
        _ ≤ (cS * (hi / lo) * mE) / cS := div_le_div_of_nonneg_right h1 hSpos.le
        _ = (hi / lo) * mE := by field_simp [hSpos.ne']
    · calc mE = (mE * cS) / cS := by field_simp [hSpos.ne']
        _ ≤ ((hi / lo) * cE * mS) / cS := div_le_div_of_nonneg_right h2 hSpos.le
        _ = (hi / lo) * (cE / cS) * mS := by ring

/-- **Gibbs-vs-uniform comparison on $S_{\beta, \varepsilon}(\mathbf{G})$**: for every $N \ge 1$,
$\beta > 0$, and $E \subseteq S_{\beta, \varepsilon}(\mathbf{G})$, $\mu_{\beta, \mathbf{G}}$
compares to uniform on $S_{\beta, \varepsilon}(\mathbf{G})$ up to $\exp(2\varepsilon \beta^2
\xi(1) N)$, and $|E| / |S_{\beta,\varepsilon}(\mathbf{G})| \le 2 e^{2\varepsilon \beta^2
\xi(1) N} \mu_{\beta, \mathbf{G}}(E) + 2(1 - \mu_{\beta, \mathbf{G}}(S_{\beta,\varepsilon}
(\mathbf{G})))$. -/
theorem gibbsMeasure_energyNearLevelSet_uniform_comparison {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β ε : ℝ} (hβ : 0 < β)
    (G : DisorderSpace N P) {E : Set (Fin N → Bool)} (hE : E ⊆ energyNearLevelSet γ β ε G) :
    ((E.ncard : ℝ) / ((energyNearLevelSet γ β ε G).ncard : ℝ)) *
        (gibbsMeasure γ β G).real (energyNearLevelSet γ β ε G) ≤
      Real.exp (2 * ε * β ^ 2 * pSpinCovSeries γ 1 * (N : ℝ)) *
        (gibbsMeasure γ β G).real E ∧
    (gibbsMeasure γ β G).real E ≤
      Real.exp (2 * ε * β ^ 2 * pSpinCovSeries γ 1 * (N : ℝ)) *
        ((E.ncard : ℝ) / ((energyNearLevelSet γ β ε G).ncard : ℝ)) *
        (gibbsMeasure γ β G).real (energyNearLevelSet γ β ε G) ∧
    (E.ncard : ℝ) / ((energyNearLevelSet γ β ε G).ncard : ℝ) ≤
      2 * Real.exp (2 * ε * β ^ 2 * pSpinCovSeries γ 1 * (N : ℝ)) *
        (gibbsMeasure γ β G).real E +
        2 * (1 - (gibbsMeasure γ β G).real (energyNearLevelSet γ β ε G)) := by
  classical
  let S := energyNearLevelSet γ β ε G
  let loE := Real.exp ((1 - ε) * β ^ 2 * pSpinCovSeries γ 1 * (N : ℝ))
  let hiE := Real.exp ((1 + ε) * β ^ 2 * pSpinCovSeries γ 1 * (N : ℝ))
  have hZpos : 0 < partitionFn γ β G := partitionFn_pos γ β G
  have hsum_bd (T : Set (Fin N → Bool)) (hTS : T ⊆ S) :
      (T.ncard : ℝ) * loE ≤ (gibbsMeasure γ β G).real T * partitionFn γ β G ∧
        (gibbsMeasure γ β G).real T * partitionFn γ β G ≤ (T.ncard : ℝ) * hiE := by
    let hT_fin := Set.toFinite T
    let T_fin := hT_fin.toFinset
    rw [gibbsMeasure_real_apply, div_mul_cancel₀ _ hZpos.ne',
      Set.ncard_eq_toFinset_card T hT_fin]
    have hsum_eq : ∑ σ : Fin N → Bool, T.indicator (fun σ ↦ Real.exp (β * hamiltonian γ G σ)) σ =
        ∑ σ ∈ T_fin, Real.exp (β * hamiltonian γ G σ) := by
      rw [← Finset.sum_subset (Finset.subset_univ T_fin)]
      · exact Finset.sum_congr rfl fun σ hσ ↦ Set.indicator_of_mem (hT_fin.mem_toFinset.mp hσ) _
      · exact fun σ _ hσ ↦ Set.indicator_of_notMem (mt hT_fin.mem_toFinset.mpr hσ) _
    rw [hsum_eq]
    have hbd (σ : Fin N → Bool) (hσ : σ ∈ T_fin) :
        loE ≤ Real.exp (β * hamiltonian γ G σ) ∧ Real.exp (β * hamiltonian γ G σ) ≤ hiE := by
      obtain ⟨h1, h2⟩ := (mem_energyNearLevelSet_iff_bounds hN hγ hβ).mp
        (hTS (hT_fin.mem_toFinset.mp hσ))
      exact ⟨Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left h1 hβ.le]),
        Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left h2 hβ.le])⟩
    exact ⟨(by rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun σ hσ ↦
        (hbd σ hσ).1),
      (by rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun σ hσ ↦
        (hbd σ hσ).2)⟩
  have hE_sum := hsum_bd E hE; have hS_sum := hsum_bd S Subset.rfl
  have hratio : hiE / loE = Real.exp (2 * ε * β ^ 2 * pSpinCovSeries γ 1 * (N : ℝ)) := by
    dsimp [hiE, loE]; rw [← Real.exp_sub]; congr 1; ring
  have hcard_le : E.ncard ≤ S.ncard := Set.ncard_le_ncard hE (Set.toFinite S)
  obtain ⟨hpart1, hpart2⟩ := ratio_mul_le_of_weighted_bounds hZpos (Real.exp_pos _) (Real.exp_pos _)
    (Nat.cast_nonneg _) (by exact_mod_cast hcard_le) measureReal_nonneg measureReal_nonneg
    hE_sum.1 hE_sum.2 hS_sum.1 hS_sum.2
  rw [hratio] at hpart1 hpart2; refine ⟨hpart1, hpart2, ?_⟩
  have hcard_ratio_le1 : (E.ncard : ℝ) / (S.ncard : ℝ) ≤ 1 := by
    rcases Nat.eq_zero_or_pos S.ncard with hS0 | hSpos
    · have hE0 : E.ncard = 0 := Nat.eq_zero_of_le_zero (hS0 ▸ hcard_le)
      rw [hE0, hS0]; simp
    · exact (div_le_one (Nat.cast_pos.mpr hSpos)).mpr (by exact_mod_cast hcard_le)
  rcases le_total (1 / 2 : ℝ) ((gibbsMeasure γ β G).real S) with hhalf | hhalf
  · have hmul_half : (1 / 2 : ℝ) * ((E.ncard : ℝ) / (S.ncard : ℝ)) ≤
        Real.exp (2 * ε * β ^ 2 * pSpinCovSeries γ 1 * (N : ℝ)) * (gibbsMeasure γ β G).real E :=
      (show (1 / 2 : ℝ) * ((E.ncard : ℝ) / (S.ncard : ℝ)) ≤
        ((E.ncard : ℝ) / (S.ncard : ℝ)) * (gibbsMeasure γ β G).real S by
        nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) E.ncard)
          (Nat.cast_nonneg (α := ℝ) S.ncard)]).trans hpart1
    linarith [sub_nonneg.mpr (measureReal_le_one (μ := gibbsMeasure γ β G) (s := S))]
  · have hterm1_nn : 0 ≤ 2 * Real.exp (2 * ε * β ^ 2 * pSpinCovSeries γ 1 * (N : ℝ)) *
        (gibbsMeasure γ β G).real E :=
      mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) measureReal_nonneg
    linarith

/-- Unbounded radial-projection generalization of Remark 1.3: removes the norm-bound
assumption $\sup_{\mathbf{G}} \|\mathcal{A}(\mathbf{G})\| \le \sqrt{B N}$ and yields
$\varepsilon_{\max} = \varepsilon_{\max}(\beta, \gamma)$, $\varepsilon_0 = \varepsilon_0(\beta,
\gamma)$, and $c_1 = c_1(\beta, L, \gamma) > 0$ (independent of $B$ and $\varepsilon$), with an
explicitly measurable exceptional subset
$E_{\mathrm{near}}(\mathbf{G}) \subseteq S_{\beta, \varepsilon}(\mathbf{G})$. -/
theorem remark_1_3_energyNearLevelSet_rarity_unbounded {P : ℕ} {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β : ℝ} (hβ_lo : upperDynThreshold γ < β)
    (hβ_hi : β < criticalInvTemp P γ) :
    ∃ ε_max > 0, ∃ ε₀ > 0,
      ∀ (L : ℝ) (hL : 0 < L),
        ∃ c₁ > 0, ∃ N₁ : ℕ, 1 ≤ N₁ ∧
          ∀ ε ∈ Ioo (0 : ℝ) ε_max,
            (∃ c_typ > 0, ∃ N_typ : ℕ, 1 ≤ N_typ ∧ ∀ N : ℕ, N_typ ≤ N →
              1 - Real.exp (-c_typ * (N : ℝ)) ≤
                ∫ G : DisorderSpace N P,
                  (gibbsMeasure γ β G).real (energyNearLevelSet γ β ε G)
                  ∂stdGaussian (DisorderSpace N P)) ∧
            ∃ E : (N : ℕ) → DisorderSpace N P → Set (Fin N → Bool),
              (∀ N : ℕ, ∀ σ : Fin N → Bool,
                MeasurableSet {G : DisorderSpace N P | σ ∈ E N G}) ∧
              (∀ N : ℕ, ∀ G : DisorderSpace N P, E N G ⊆ energyNearLevelSet γ β ε G) ∧
              ∃ c₀ > 0, ∃ N₀ : ℕ, N₁ ≤ N₀ ∧
                (∀ N : ℕ, N₀ ≤ N →
                  ∫ G : DisorderSpace N P,
                    ((E N G).ncard : ℝ) / ((energyNearLevelSet γ β ε G).ncard : ℝ)
                    ∂stdGaussian (DisorderSpace N P) ≤ Real.exp (-c₀ * (N : ℝ))) ∧
                (∀ N : ℕ, N₀ ≤ N →
                  ∀ mA : DisorderSpace N P → EuclideanSpace ℝ (Fin N),
                    LipschitzWith ⟨L, hL.le⟩ mA →
                    (stdGaussian (DisorderSpace N P)).real
                        {G : DisorderSpace N P |
                          mA G ∉ spinVec '' energyNearLevelSet γ β ε G} ≤ ε₀ →
                      1 - Real.exp (-c₁ * (N : ℝ)) ≤
                        (stdGaussian (DisorderSpace N P)).real
                          {G : DisorderSpace N P | mA G ∈ spinVec '' E N G} +
                        4 * (stdGaussian (DisorderSpace N P)).real
                          {G : DisorderSpace N P |
                            mA G ∉ spinVec '' energyNearLevelSet γ β ε G}) := by
  obtain ⟨ε_ogp, hε_ogp0, _, c, hc, lbq, ubq, hlbq0, hlbq_ubq, hubq1, N₀_ogp, hN₀_ogp,
    hτ_bd, hunp_bd⟩ := soft_ogp_general hγ hβ_lo hβ_hi
  have hβ_pos : 0 < β := (upperDynThreshold_nonneg hγ).trans_lt hβ_lo
  have hden : 0 < 8 * β ^ 2 * pSpinCovSeries γ 1 :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hβ_pos)) hγ.covSeries_one_pos
  set δ : ℝ := (ubq - lbq) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set ε₀ : ℝ := min (δ / 2) (δ / (4 * 4))
  refine ⟨min ε_ogp (c / (8 * β ^ 2 * pSpinCovSeries γ 1)),
    lt_min hε_ogp0 (div_pos hc hden), ε₀,
    lt_min (half_pos hδ) (div_pos hδ (by norm_num)), fun L hL ↦ ?_⟩
  set K : ℕ := Nat.ceil (10 * L ^ 2 / (ubq - lbq)) + 1
  obtain ⟨c₁, hc₁, N₁, hN₀_le_N₁, hN₁_1, hcore⟩ := algo_rarity_of_softOGP_family γ ((1 - ε_ogp) * β)
    c lbq ubq L hc hlbq0 hlbq_ubq hubq1 hL hN₀_ogp
    (fun N hN σ₀ ↦ hunp_bd N hN ((1 - ε_ogp) * β) ⟨le_rfl, by nlinarith⟩ σ₀)
    (B := 4) (by norm_num)
  refine ⟨c₁, hc₁, N₁, hN₁_1, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_le_ogp : ε ≤ ε_ogp := hε.2.le.trans (min_le_left _ _)
  have hε_rate : 2 * ε * β ^ 2 * pSpinCovSeries γ 1 < c / 4 := by
    have hmul := (lt_div_iff₀ hden).mp (hε.2.trans_le (min_le_right _ _)); linarith
  obtain ⟨c_typ, hc_typ, N_typ, hN_typ, hnear_conc⟩ :=
    expected_gibbsMeasure_energyNearLevelSet_ge hγ hβ_pos hβ_hi hε_pos
  refine ⟨⟨c_typ, hc_typ, N_typ, hN_typ, hnear_conc⟩, ?_⟩
  let E : (N : ℕ) → DisorderSpace N P → Set (Fin N → Bool) :=
    fun N G ↦ exceptionalNearSet γ β ε lbq ubq c K G
  have hE_sub (N : ℕ) (G : DisorderSpace N P) : E N G ⊆ energyNearLevelSet γ β ε G :=
    exceptionalNearSet_subset_energyNearLevelSet γ β ε lbq ubq c K G
  have hE_eq_of (N : ℕ) : E N =
      exceptionalSetOf (energyNearLevelSet (N := N) (P := P) γ β ε) lbq ubq c K := by
    funext G; ext σ
    simp only [E, mem_exceptionalNearSet_iff, mem_exceptionalNearSliceSet_iff,
      mem_exceptionalSetOf_iff, mem_exceptionalSliceSetOf_iff]
  have hE_meas (N : ℕ) (σ : Fin N → Bool) :
      MeasurableSet {G : DisorderSpace N P | σ ∈ E N G} := by
    simpa only [hE_eq_of N] using measurableSet_mem_exceptionalSetOf (P := P)
      (energyNearLevelSet γ β ε) (measurableSet_mem_energyNearLevelSet' γ β ε) lbq ubq c K σ
  set c_rem : ℝ := c / 2 - 2 * ε * β ^ 2 * pSpinCovSeries γ 1
  set c₀ : ℝ := min (c / 8) (c_typ / 2)
  have hc₀_le : c₀ ≤ min ((c / 4) / 2) (c_typ / 2) :=
    le_min ((min_le_left _ _).trans (by linarith)) (min_le_right _ _)
  obtain ⟨N_abs, _, hN_abs⟩ := eventually_two_exp_absorb (a := c / 4) (b := c_typ) (c := c₀)
    (by positivity) hc_typ hc₀_le (A := 2 * (K : ℝ)) (B := 2) (by positivity) zero_le_two
  set N₀ : ℕ := max N₁ (max N_typ N_abs)
  refine ⟨E, hE_meas, hE_sub, c₀, lt_min (by positivity) (half_pos hc_typ), N₀,
    le_max_left _ _, fun N hN ↦ ?_, fun N hN mA hmA hmA_near ↦ ?_⟩
  · have hN_N₁ : N₁ ≤ N := (le_max_left _ _).trans hN
    have hN_ogp : N₀_ogp ≤ N := hN₀_le_N₁.trans hN_N₁
    have hN1 : 1 ≤ N := hN₀_ogp.trans hN_ogp
    let γM := stdGaussian (DisorderSpace N P)
    have hratio_int : Integrable (fun G ↦
        ((E N G).ncard : ℝ) / ((energyNearLevelSet γ β ε G).ncard : ℝ)) γM := by
      refine integrable_of_nonneg_le_one _ ((measurable_ncard_pred (E N) (hE_meas N)).div
        (measurable_ncard_pred _ (measurableSet_mem_energyNearLevelSet' γ β ε)))
        (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun G ↦ ?_)
      have hcard_le := Set.ncard_le_ncard (hE_sub N G) (Set.toFinite _)
      rcases Nat.eq_zero_or_pos (energyNearLevelSet γ β ε G).ncard with hS0 | hSpos
      · have hE0 : (E N G).ncard = 0 := Nat.eq_zero_of_le_zero (hS0 ▸ hcard_le)
        rw [hE0, hS0]; simp
      · exact (div_le_one (Nat.cast_pos.mpr hSpos)).mpr (by exact_mod_cast hcard_le)
    have hgibbs_E_int := integrable_gibbsMeasure_real_pred' γ β (E N) (hE_meas N)
    have hgibbs_S_int := integrable_gibbsMeasure_real_pred' γ β
      (energyNearLevelSet (N := N) (P := P) γ β ε)
      (measurableSet_mem_energyNearLevelSet' (N := N) (P := P) γ β ε)
    have hsub_S_int : Integrable
        (fun G ↦ 2 * (1 - (gibbsMeasure γ β G).real (energyNearLevelSet γ β ε G))) γM :=
      ((integrable_const (1 : ℝ)).sub hgibbs_S_int).const_mul 2
    have hterm1_int : Integrable (fun G ↦
        2 * Real.exp (2 * ε * β ^ 2 * pSpinCovSeries γ 1 * (N : ℝ)) *
          (gibbsMeasure γ β G).real (E N G)) γM :=
      hgibbs_E_int.const_mul _
    have hmono :
        ∫ G, ((E N G).ncard : ℝ) / ((energyNearLevelSet γ β ε G).ncard : ℝ) ∂γM ≤
          ∫ G, (2 * Real.exp (2 * ε * β ^ 2 * pSpinCovSeries γ 1 * (N : ℝ)) *
              (gibbsMeasure γ β G).real (E N G) +
            2 * (1 - (gibbsMeasure γ β G).real (energyNearLevelSet γ β ε G))) ∂γM :=
      integral_mono hratio_int (hterm1_int.add hsub_S_int)
        (fun G ↦ (gibbsMeasure_energyNearLevelSet_uniform_comparison hN1 hγ hβ_pos G
          (hE_sub N G)).2.2)
    rw [integral_add hterm1_int hsub_S_int, integral_const_mul, integral_const_mul,
      integral_sub (integrable_const (1 : ℝ)) hgibbs_S_int, integral_const,
      probReal_univ, one_smul] at hmono
    have hE_gibbs_le : ∫ G, (gibbsMeasure γ β G).real (E N G) ∂γM ≤
        (K : ℝ) * Real.exp (-c * (N : ℝ) / 2) := by
      rw [hE_eq_of N]
      exact expected_gibbsMeasure_exceptionalSetOf_le γ β (energyNearLevelSet γ β ε)
        (measurableSet_mem_energyNearLevelSet' γ β ε) K fun τ hτ ↦
        ogp_prod_integral_mono γ β ((1 - ε_ogp) * β) lbq ubq c τ (energyNearLevelSet γ β ε)
          (measurableSet_mem_energyNearLevelSet' γ β ε)
          (fun G ↦ energyNearLevelSet_subset_energySuperLevelSet hN1 hγ hβ_pos hε_le_ogp G)
          (hτ_bd τ hτ N hN_ogp)
    have hterm1 : 2 * Real.exp (2 * ε * β ^ 2 * pSpinCovSeries γ 1 * (N : ℝ)) *
          ∫ G, (gibbsMeasure γ β G).real (E N G) ∂γM ≤
        2 * (K : ℝ) * Real.exp (-(c / 4) * (N : ℝ)) := by
      have hexp_mul : 2 * Real.exp (2 * ε * β ^ 2 * pSpinCovSeries γ 1 * (N : ℝ)) *
            ((K : ℝ) * Real.exp (-c * (N : ℝ) / 2)) =
          2 * (K : ℝ) * Real.exp (-c_rem * (N : ℝ)) := by
        rw [show 2 * Real.exp (2 * ε * β ^ 2 * pSpinCovSeries γ 1 * (N : ℝ)) *
            ((K : ℝ) * Real.exp (-c * (N : ℝ) / 2)) =
            2 * (K : ℝ) * (Real.exp (2 * ε * β ^ 2 * pSpinCovSeries γ 1 * (N : ℝ)) *
              Real.exp (-c * (N : ℝ) / 2)) by ring, ← Real.exp_add]
        congr 2; dsimp [c_rem]; ring
      have hcrem_le : Real.exp (-c_rem * (N : ℝ)) ≤ Real.exp (-(c / 4) * (N : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (by dsimp [c_rem]; linarith) (Nat.cast_nonneg N))
      exact (mul_le_mul_of_nonneg_left hE_gibbs_le (mul_nonneg zero_le_two
        (Real.exp_pos _).le)).trans (hexp_mul.le.trans (mul_le_mul_of_nonneg_left hcrem_le
          (by positivity)))
    have hterm2 := hnear_conc N (((le_max_left _ _).trans (le_max_right _ _)).trans hN)
    have hcomb_exp := hN_abs N (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
    change 2 * (K : ℝ) * Real.exp (-(c / 4) * (N : ℝ)) + 2 * Real.exp (-c_typ * (N : ℝ)) ≤
      Real.exp (-c₀ * (N : ℝ)) at hcomb_exp
    linarith
  · have hN_N₁ : N₁ ≤ N := (le_max_left _ _).trans hN
    have hN1 : 1 ≤ N := hN₁_1.trans hN_N₁
    have hR_nn : 0 ≤ 2 * Real.sqrt N := by positivity
    let mA' : DisorderSpace N P → EuclideanSpace ℝ (Fin N) :=
      radialProj (2 * Real.sqrt N) ∘ mA
    have hmA'_lip : LipschitzWith ⟨L, hL.le⟩ mA' := by
      rw [← one_mul (⟨L, hL.le⟩ : ℝ≥0)]
      exact (lipschitzWith_one_radialProj hR_nn).comp hmA
    have hmA'_bd : ∀ G : DisorderSpace N P, ‖mA' G‖ ≤ Real.sqrt (4 * (N : ℝ)) := fun G ↦ by
      have h4 : Real.sqrt (4 * (N : ℝ)) = 2 * Real.sqrt N := by
        rw [show (4 : ℝ) * (N : ℝ) = (2 : ℝ) ^ 2 * (N : ℝ) by norm_num,
          Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
      exact h4 ▸ norm_radialProj_le hR_nn (mA G)
    have hS_eq : {G : DisorderSpace N P | mA' G ∉ spinVec '' energyNearLevelSet γ β ε G} =
        {G : DisorderSpace N P | mA G ∉ spinVec '' energyNearLevelSet γ β ε G} := by
      ext G; simp [mA', mem_spinVec_image_radialProj_iff hN1]
    have hE_eq : {G : DisorderSpace N P | mA' G ∈ spinVec '' E N G} =
        {G : DisorderSpace N P | mA G ∈ spinVec '' E N G} := by
      ext G; simp [mA', mem_spinVec_image_radialProj_iff hN1]
    rw [← hE_eq, ← hS_eq]
    have hres := hcore (fun N G ↦ energyNearLevelSet γ β ε G)
      (fun N σ ↦ measurableSet_mem_energyNearLevelSet' γ β ε σ)
      (fun N hN G ↦ energyNearLevelSet_subset_energySuperLevelSet hN hγ hβ_pos hε_le_ogp G)
      N hN_N₁ mA' hmA'_lip hmA'_bd (hS_eq ▸ hmA_near)
    have hE_eq_G : (fun G : DisorderSpace N P ↦ E N G) =
        fun G ↦ exceptionalSetOf (fun G ↦ energyNearLevelSet γ β ε G) lbq ubq c K G := by
      simpa using hE_eq_of N
    simpa only [hE_eq_G] using hres

/-- **Remark 1.3**: for any nontrivial finite-degree mixture $\gamma$ and
$\beta \in (\bar{\beta}_d, \beta_c)$, there exist $\varepsilon_{\max} = \varepsilon_{\max}(\beta,
\gamma) > 0$ and $\varepsilon_0 = \varepsilon_0(\beta, \gamma) > 0$ such that for every $L > 0$,
there exist $c_1 = c_1(\beta, L, \gamma) > 0$ and $N_1 \ge 1$ such that for every
$\varepsilon \in (0, \varepsilon_{\max})$:
1. $S_{\beta, \varepsilon}(\mathbf{G})$ retains typical-energy Gibbs concentration,
2. there is a measurable subset
   $E_{\mathrm{near}}(\mathbf{G}) \subseteq S_{\beta, \varepsilon}(\mathbf{G})$ with
   $\mathbb{E}[|E_{\mathrm{near}}(\mathbf{G})| / |S_{\beta, \varepsilon}(\mathbf{G})|] \le
   e^{-c_0 N}$ ($c_0$ independent of $B$ and $\mathcal{A}$), and
3. for every $B > 0$, $N \ge N_0$, and $L$-Lipschitz algorithm $\mathcal{A}$ with
   $\|\mathcal{A}(\mathbf{G})\| \le \sqrt{BN}$ and
   $\mathbb{P}(\mathcal{A}(\mathbf{G}) \notin S_{\beta, \varepsilon}(\mathbf{G})) \le
   \varepsilon_0$, $\mathbb{P}(\mathcal{A}(\mathbf{G}) \in E_{\mathrm{near}}(\mathbf{G})) +
   4\mathbb{P}(\mathcal{A}(\mathbf{G}) \notin S_{\beta, \varepsilon}(\mathbf{G})) \ge
   1 - e^{-c_1 N}$. -/
theorem remark_1_3_energyNearLevelSet_rarity {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    {β : ℝ} (hβ_lo : upperDynThreshold γ < β) (hβ_hi : β < criticalInvTemp P γ) :
    ∃ ε_max > 0, ∃ ε₀ > 0,
      ∀ (L : ℝ) (hL : 0 < L),
        ∃ c₁ > 0, ∃ N₁ : ℕ, 1 ≤ N₁ ∧
          ∀ ε ∈ Ioo (0 : ℝ) ε_max,
            (∃ c_typ > 0, ∃ N_typ : ℕ, 1 ≤ N_typ ∧ ∀ N : ℕ, N_typ ≤ N →
              1 - Real.exp (-c_typ * (N : ℝ)) ≤
                ∫ G : DisorderSpace N P,
                  (gibbsMeasure γ β G).real (energyNearLevelSet γ β ε G)
                  ∂stdGaussian (DisorderSpace N P)) ∧
            ∃ E : (N : ℕ) → DisorderSpace N P → Set (Fin N → Bool),
              (∀ N : ℕ, ∀ σ : Fin N → Bool,
                MeasurableSet {G : DisorderSpace N P | σ ∈ E N G}) ∧
              (∀ N : ℕ, ∀ G : DisorderSpace N P, E N G ⊆ energyNearLevelSet γ β ε G) ∧
              ∃ c₀ > 0, ∃ N₀ : ℕ, N₁ ≤ N₀ ∧
                (∀ N : ℕ, N₀ ≤ N →
                  ∫ G : DisorderSpace N P,
                    ((E N G).ncard : ℝ) / ((energyNearLevelSet γ β ε G).ncard : ℝ)
                    ∂stdGaussian (DisorderSpace N P) ≤ Real.exp (-c₀ * (N : ℝ))) ∧
                (∀ B : ℝ, 0 < B →
                  ∀ N : ℕ, N₀ ≤ N →
                    ∀ mA : DisorderSpace N P → EuclideanSpace ℝ (Fin N),
                      LipschitzWith ⟨L, hL.le⟩ mA →
                      (∀ G : DisorderSpace N P, ‖mA G‖ ≤ Real.sqrt (B * (N : ℝ))) →
                      (stdGaussian (DisorderSpace N P)).real
                          {G : DisorderSpace N P |
                            mA G ∉ spinVec '' energyNearLevelSet γ β ε G} ≤ ε₀ →
                        1 - Real.exp (-c₁ * (N : ℝ)) ≤
                          (stdGaussian (DisorderSpace N P)).real
                            {G : DisorderSpace N P | mA G ∈ spinVec '' E N G} +
                          4 * (stdGaussian (DisorderSpace N P)).real
                            {G : DisorderSpace N P |
                              mA G ∉ spinVec '' energyNearLevelSet γ β ε G}) := by
  obtain ⟨ε_max, hε_max, ε₀, hε₀, hmain⟩ :=
    remark_1_3_energyNearLevelSet_rarity_unbounded hγ hβ_lo hβ_hi
  refine ⟨ε_max, hε_max, ε₀, hε₀, fun L hL ↦ ?_⟩
  obtain ⟨c₁, hc₁, N₁, hN₁, hε_all⟩ := hmain L hL
  refine ⟨c₁, hc₁, N₁, hN₁, fun ε hε ↦ ?_⟩
  obtain ⟨htyp, E, hE_meas, hE_sub, c₀, hc₀, N₀, hN₀, hratio, halg⟩ := hε_all ε hε
  exact ⟨htyp, E, hE_meas, hE_sub, c₀, hc₀, N₀, hN₀, hratio,
    fun _ _ N hN mA hmA _ hmA_fail ↦ halg N hN mA hmA hmA_fail⟩

end Papers.arxiv_2412_03511
