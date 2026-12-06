module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin, Julian Newman and Raphael Römer, "Contrasting chaotic and stochastic forcing: tipping
windows and attractor crises", arXiv:2405.11680 (v1), https://arxiv.org/abs/2405.11680. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2405_11680.AutonomousRegime
public import Papers.arxiv_2405_11680.BasinStructure
public import Papers.arxiv_2405_11680.GlobalContractionBasin
public import Papers.arxiv_2405_11680.PhysicalMeasures
public import Papers.arxiv_2405_11680.RegionDSupports

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Global Parameter-Space Synthesis, Bifurcation Geometry, and Non-Vacuity (`arXiv:2405.11680v1`)

This synthesis module connects the upper/lower-branch attractors (`UpperBranch`,
`LowerBranch`, `PhysicalMeasures`), chaotic-saddle basin boundaries (`RepellerBranch`,
`BasinStructure`), fused-attractor regime `regionD` (`RegionDSupports`), and global contraction
theory `regionTildeD` / `regionTildeDNeg` (`GlobalContraction`, `GlobalContractionBasin`):

1. **Uniqueness on $S^\pm \setminus \mathrm{A}$** (Section 3.1, line 336 & `sec:App_basinmu`):
   throughout $\mathrm{C}^+ \cup \mathrm{B}^+$ (resp. $\mathrm{C}^- \cup \mathrm{B}^-$),
   $\mu^+_{\beta,\sigma}$ (resp. $\mu^-_{\beta,\sigma}$) is the unique $G_{\beta,\sigma}$-invariant
   probability measure with $\theta$-marginal $\mathbb{P}$.
2. **Global contraction containment and bistability exclusion** (Section 3.1, lines 365–366):
   $(S^- \cup S^+) \setminus \mathrm{A} \subseteq \tilde{\mathrm{D}}_{\lambda < 0}$ and
   $\tilde{\mathrm{D}} \cap \mathrm{A} = \emptyset$.
3. **Hausdorff continuity vs. crisis discontinuity** (Section 3.1, line 384):
   $(\beta, \sigma) \mapsto \mathcal{A}_{\beta,\sigma}$ is Hausdorff-continuous on
   $(S^- \cup S^+) \setminus \mathrm{A}$, yet admits no Hausdorff-continuous extension into
   $\mathrm{D}$ across the boundary between $\mathrm{C}^+$ and $\mathrm{D}$ (because Proposition
   9 forces $(a^-_{\beta-\sigma}, \pi) \in \mathcal{A}_{\beta,\sigma}$ for every
   $(\beta, \sigma) \in \mathrm{D} \cap \tilde{\mathrm{D}}$, keeping it bounded away from
   $\mathcal{A}^+_{\beta,\sigma} \subseteq [x^*, \infty) \times \mathbb{S}^1$ on $S^+ \setminus
   \mathrm{A}$, and symmetrically for $\mathrm{C}^-$ and $\mathcal{A}^-_{\beta,\sigma}$).
4. **Conjecture equivalence & conditional weak continuity** (Section 3.1, lines 382–384):
   $\mathrm{D} \subseteq \tilde{\mathrm{D}}_{\lambda < 0} \iff (\tilde{\mathrm{D}} =
   (\mathbb{R} \times [0, \infty)) \setminus \mathrm{A} \land \tilde{\mathrm{D}}_{\lambda < 0} =
   (\mathbb{R} \times [0, \infty)) \setminus \mathrm{A})$, under which $\mu_{\beta,\sigma}$
   varies weakly continuously on $(\mathbb{R} \times [0, \infty)) \setminus \mathrm{A}$.
5. **Canonical $\alpha = 2$ intended-domain non-vacuity checks**: explicit parameters in
   $\mathrm{int}(\mathrm{A})$, $L^\pm \setminus \{(\pm\beta^*, 0)\}$, $\mathrm{C}^\pm$,
   $\mathrm{B}^\pm$, and $\mathrm{D}$ verifying all joint standing hypotheses simultaneously on
   non-degenerate $\alpha = 2, \sigma > 0$ dynamics.

## Source correspondence

* Section 3.1 (pp. 9–11, lines 276–389), Appendix A.15 (`sec:App_basinmu`), and
  Appendices A.16–A.19.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal Topology
open scoped Papers.arxiv_2405_11680

namespace Papers.arxiv_2405_11680

/-! ### Section 1: Partition identities and uniqueness on $S^\pm \setminus \mathrm{A}$ -/

lemma regionSPlus_sdiff_regionA_eq {α : ℝ} (hα : 1 < α) :
    regionSPlus α \ regionA α = regionCPlus α ∪ regionBPlus α := by
  ext p
  simp only [Set.mem_sdiff, Set.mem_union, mem_regionCPlus_iff, mem_regionBPlus_iff]
  constructor
  · rintro ⟨hpS, hnotA⟩
    rw [mem_regionSPlus_iff] at hpS
    rw [mem_regionA_iff] at hnotA
    have hgt : critParam α < p.1 + p.2 := lt_of_not_ge fun hle ↦ hnotA ⟨hpS.1, hpS.2, hle⟩
    rcases le_or_gt (p.1 - p.2) (critParam α) with hle | hlt
    · exact Or.inl ⟨hpS.1, hpS.2, hle, hgt⟩
    · exact Or.inr ⟨hpS.1, hlt⟩
  · rintro (⟨hσ, hsub, _, hgt⟩ | ⟨hσ, hlt⟩)
    · exact ⟨mem_regionSPlus_iff.mpr ⟨hσ, hsub⟩, fun hA ↦ hgt.not_ge (mem_regionA_iff.mp hA).2.2⟩
    · exact ⟨mem_regionSPlus_iff.mpr ⟨hσ, by linarith [critParam_pos hα]⟩,
        fun hA ↦ by linarith [(mem_regionA_iff.mp hA).2.2, critParam_pos hα]⟩

lemma regionSMinus_sdiff_regionA_eq {α : ℝ} (hα : 1 < α) :
    regionSMinus α \ regionA α = regionCMinus α ∪ regionBMinus α := by
  ext p
  simp only [Set.mem_sdiff, Set.mem_union, mem_regionCMinus_iff, mem_regionBMinus_iff]
  constructor
  · rintro ⟨hpM, hnotA⟩
    rw [mem_regionSMinus_iff] at hpM
    rw [mem_regionA_iff] at hnotA
    have hlt : p.1 - p.2 < -critParam α := lt_of_not_ge fun hge ↦ hnotA ⟨hpM.1, hge, hpM.2⟩
    rcases le_or_gt (-critParam α) (p.1 + p.2) with hge | hltB
    · exact Or.inl ⟨hpM.1, hlt, hge, hpM.2⟩
    · exact Or.inr ⟨hpM.1, hltB⟩
  · rintro (⟨hσ, hlt, _, hadd⟩ | ⟨hσ, hlt⟩)
    · exact ⟨mem_regionSMinus_iff.mpr ⟨hσ, hadd⟩, fun hA ↦ hlt.not_ge (mem_regionA_iff.mp hA).2.1⟩
    · exact ⟨mem_regionSMinus_iff.mpr ⟨hσ, by linarith [critParam_pos hα]⟩,
        fun hA ↦ by linarith [(mem_regionA_iff.mp hA).2.1, critParam_pos hα]⟩

lemma regionSPlus_sdiff_regionA_subset_regionSPlus_sdiff_crit {α : ℝ} (hα : 1 < α) :
    regionSPlus α \ regionA α ⊆ regionSPlus α \ {(-critParam α, (0 : ℝ))} := by
  intro p hp
  have hpS : p ∈ regionSPlus α := hp.1
  refine ⟨hpS, fun hEq ↦ hp.2 ?_⟩
  rw [hEq, mem_regionA_iff]
  exact ⟨le_rfl, by ring_nf; rfl, by linarith [critParam_pos hα]⟩

lemma regionSMinus_sdiff_regionA_subset_regionSMinus_sdiff_crit {α : ℝ} (hα : 1 < α) :
    regionSMinus α \ regionA α ⊆ regionSMinus α \ {(critParam α, (0 : ℝ))} := by
  intro p hp
  have hpS : p ∈ regionSMinus α := hp.1
  refine ⟨hpS, fun hEq ↦ hp.2 ?_⟩
  rw [hEq, mem_regionA_iff]
  exact ⟨le_rfl, by linarith [critParam_pos hα], by ring_nf; rfl⟩

lemma exists_fullMeasure_prod_subset_measureBasin_upperMeasure_of_sdiff {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α \ regionA α) :
    ∃ R : Set Circle2Pi, MeasurableSet R ∧ circleProbMeasure Rᶜ = 0 ∧
      (Set.univ : Set ℝ) ×ˢ R ⊆ measureBasin (skewMap α β σ) (upperMeasure α β σ) := by
  have hS : (β, σ) ∈ regionSPlus α := hp.1
  obtain ⟨R₀, hR₀_m, hR₀_0, hR₀_sub⟩ := exists_fullMeasure_subset_measureBasin_upperMeasure hα hS
  rw [regionSPlus_sdiff_regionA_eq hα] at hp
  rcases hp with hpC | hpB
  · obtain ⟨E, hE_m, hE_0, hE_sub⟩ :=
      exists_fullMeasure_prod_subset_basinOfAttraction_upperAttr_of_regionCPlus hα hpC
    refine ⟨E ∩ R₀, hE_m.inter hR₀_m, ?_, fun ⟨x, θ⟩ ⟨_, hθ⟩ ↦
      hR₀_sub x θ hθ.2 (hE_sub ⟨mem_univ x, hθ.1⟩)⟩
    rw [Set.compl_inter]
    exact measure_union_null hE_0 hR₀_0
  · refine ⟨R₀, hR₀_m, hR₀_0, fun ⟨x, θ⟩ ⟨_, hθ⟩ ↦ hR₀_sub x θ hθ ?_⟩
    rw [basinOfAttraction_upperAttr_eq_univ_of_regionBPlus hα hpB]
    exact mem_univ _

lemma exists_fullMeasure_prod_subset_measureBasin_lowerMeasure_of_sdiff {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α \ regionA α) :
    ∃ R : Set Circle2Pi, MeasurableSet R ∧ circleProbMeasure Rᶜ = 0 ∧
      (Set.univ : Set ℝ) ×ˢ R ⊆ measureBasin (skewMap α β σ) (lowerMeasure α β σ) := by
  have hS : (β, σ) ∈ regionSMinus α := hp.1
  obtain ⟨R₀, hR₀_m, hR₀_0, hR₀_sub⟩ := exists_fullMeasure_subset_measureBasin_lowerMeasure hα hS
  rw [regionSMinus_sdiff_regionA_eq hα] at hp
  rcases hp with hpC | hpB
  · obtain ⟨E, hE_m, hE_0, hE_sub⟩ :=
      exists_fullMeasure_prod_subset_basinOfAttraction_lowerAttr_of_regionCMinus hα hpC
    refine ⟨E ∩ R₀, hE_m.inter hR₀_m, ?_, fun ⟨x, θ⟩ ⟨_, hθ⟩ ↦
      hR₀_sub x θ hθ.2 (hE_sub ⟨mem_univ x, hθ.1⟩)⟩
    rw [Set.compl_inter]
    exact measure_union_null hE_0 hR₀_0
  · refine ⟨R₀, hR₀_m, hR₀_0, fun ⟨x, θ⟩ ⟨_, hθ⟩ ↦ hR₀_sub x θ hθ ?_⟩
    rw [basinOfAttraction_lowerAttr_eq_univ_of_regionBMinus hα hpB]
    exact mem_univ _

/-- Throughout $S^+ \setminus \mathrm{A} = \mathrm{C}^+ \cup \mathrm{B}^+$, $\mu^+_{\beta,\sigma}$
is the unique $G_{\beta,\sigma}$-invariant probability measure with $\theta$-marginal $\mathbb{P}$
(Section 3.1, line 336 & Appendix A.15, line 1037). -/
theorem eq_upperMeasure_of_invariant_of_mem_regionSPlus_sdiff {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α \ regionA α) {μ : ProbabilityMeasure (ℝ × Circle2Pi)}
    (hmp : MeasurePreserving (skewMap α β σ)
      (μ : Measure (ℝ × Circle2Pi)) (μ : Measure (ℝ × Circle2Pi)))
    (hmarg : (μ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure) :
    μ = upperMeasure α β σ := by
  obtain ⟨R, hR_m, hR_0, hsub⟩ :=
    exists_fullMeasure_prod_subset_measureBasin_upperMeasure_of_sdiff hα hp
  exact eq_of_invariant_of_ae_prod_subset_measureBasin (by linarith)
    (ergodic_upperMeasure (by linarith) β σ).toMeasurePreserving
    (upperMeasure_map_snd α β σ) hR_m hR_0 hsub hmp hmarg

/-- Throughout $S^- \setminus \mathrm{A} = \mathrm{C}^- \cup \mathrm{B}^-$, $\mu^-_{\beta,\sigma}$
is the unique $G_{\beta,\sigma}$-invariant probability measure with $\theta$-marginal $\mathbb{P}$
(Section 3.1, line 336 & Appendix A.15, line 1041). -/
theorem eq_lowerMeasure_of_invariant_of_mem_regionSMinus_sdiff {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α \ regionA α) {μ : ProbabilityMeasure (ℝ × Circle2Pi)}
    (hmp : MeasurePreserving (skewMap α β σ)
      (μ : Measure (ℝ × Circle2Pi)) (μ : Measure (ℝ × Circle2Pi)))
    (hmarg : (μ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure) :
    μ = lowerMeasure α β σ := by
  obtain ⟨R, hR_m, hR_0, hsub⟩ :=
    exists_fullMeasure_prod_subset_measureBasin_lowerMeasure_of_sdiff hα hp
  exact eq_of_invariant_of_ae_prod_subset_measureBasin (by linarith)
    (ergodic_lowerMeasure (by linarith) β σ).toMeasurePreserving
    (lowerMeasure_map_snd α β σ) hR_m hR_0 hsub hmp hmarg

/-! ### Section 2: $(S^- \cup S^+) \setminus \mathrm{A} \subseteq \tilde{\mathrm{D}}_{\lambda<0}$
and $\tilde{\mathrm{D}} \cap \mathrm{A} = \emptyset$ (`lines 365–366`) -/

/-- Both $(S^+ \setminus \mathrm{A})$ and $(S^- \setminus \mathrm{A})$, i.e.
$(S^- \cup S^+) \setminus \mathrm{A}$, are contained in $\tilde{\mathrm{D}}_{\lambda < 0}$
(Section 3.1, line 365). -/
theorem regionS_union_sdiff_regionA_subset_regionTildeDNeg {α : ℝ} (hα : 1 < α) :
    (regionSMinus α ∪ regionSPlus α) \ regionA α ⊆ regionTildeDNeg α := by
  intro ⟨β, σ⟩ hp
  have hp_param : (β, σ) ∈ paramSpace := by
    rcases hp.1 with hM | hP
    · exact mem_paramSpace_iff.mpr hM.1
    · exact mem_paramSpace_iff.mpr hP.1
  rcases hp.1 with hM | hP
  · have hMs : (β, σ) ∈ regionSMinus α \ regionA α := ⟨hM, hp.2⟩
    have hD : (β, σ) ∈ regionTildeD α :=
      (mem_regionTildeD_iff_existsUnique_invariant (by linarith) hp_param).mpr
        ⟨lowerMeasure α β σ,
          ⟨(ergodic_lowerMeasure (by linarith) β σ).toMeasurePreserving,
            lowerMeasure_map_snd α β σ⟩,
          fun μ ⟨hmp, hmarg⟩ ↦ eq_lowerMeasure_of_invariant_of_mem_regionSMinus_sdiff hα hMs
            hmp hmarg⟩
    refine mem_regionTildeDNeg_iff.mpr ⟨hD, ?_⟩
    rw [globalMeasure_eq_lowerMeasure_of_mem_regionTildeD (by linarith) hD]
    exact fiberLE_lowerMeasure_neg hα hM
      (regionSMinus_sdiff_regionA_subset_regionSMinus_sdiff_crit hα hMs).2
  · have hPs : (β, σ) ∈ regionSPlus α \ regionA α := ⟨hP, hp.2⟩
    have hD : (β, σ) ∈ regionTildeD α :=
      (mem_regionTildeD_iff_existsUnique_invariant (by linarith) hp_param).mpr
        ⟨upperMeasure α β σ,
          ⟨(ergodic_upperMeasure (by linarith) β σ).toMeasurePreserving,
            upperMeasure_map_snd α β σ⟩,
          fun μ ⟨hmp, hmarg⟩ ↦ eq_upperMeasure_of_invariant_of_mem_regionSPlus_sdiff hα hPs
            hmp hmarg⟩
    refine mem_regionTildeDNeg_iff.mpr ⟨hD, ?_⟩
    rw [globalMeasure_eq_upperMeasure]
    exact fiberLE_upperMeasure_neg hα hP
      (regionSPlus_sdiff_regionA_subset_regionSPlus_sdiff_crit hα hPs).2

/-- On $S^- \setminus \mathrm{A}$, `globalMeasure` coincides with `lowerMeasure` and `globalAttr`
coincides with `lowerAttr`. -/
theorem globalMeasure_and_globalAttr_eq_lower_of_regionSMinus_sdiff {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α \ regionA α) :
    (β, σ) ∈ regionTildeDNeg α ∧
      globalMeasure α β σ = lowerMeasure α β σ ∧
      globalAttr α β σ = lowerAttr α β σ := by
  have hTD : (β, σ) ∈ regionTildeDNeg α :=
    regionS_union_sdiff_regionA_subset_regionTildeDNeg hα ⟨Or.inl hp.1, hp.2⟩
  refine ⟨hTD, ?_, ?_⟩
  · exact globalMeasure_eq_lowerMeasure_of_mem_regionTildeD (by linarith)
      (regionTildeDNeg_subset_regionTildeD α hTD)
  · exact globalAttr_eq_lowerAttr hα hp.1 (regionTildeDNeg_subset_regionTildeD α hTD)

/-- On $S^+ \setminus \mathrm{A}$, `globalMeasure` coincides with `upperMeasure` and `globalAttr`
coincides with `upperAttr`. -/
theorem globalMeasure_and_globalAttr_eq_upper_of_regionSPlus_sdiff {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α \ regionA α) :
    (β, σ) ∈ regionTildeDNeg α ∧
      globalMeasure α β σ = upperMeasure α β σ ∧
      globalAttr α β σ = upperAttr α β σ := by
  have hTD : (β, σ) ∈ regionTildeDNeg α :=
    regionS_union_sdiff_regionA_subset_regionTildeDNeg hα ⟨Or.inr hp.1, hp.2⟩
  exact ⟨hTD, globalMeasure_eq_upperMeasure α β σ, globalAttr_eq_upperAttr hα hp.1⟩

/-- Bistability excludes global contraction: $\tilde{\mathrm{D}} \cap \mathrm{A} = \emptyset$
(Section 3.1, line 365). -/
theorem disjoint_regionTildeD_regionA {α : ℝ} (hα : 1 < α) :
    Disjoint (regionTildeD α) (regionA α) := by
  rw [Set.disjoint_left]
  intro ⟨β, σ⟩ hD hA
  have hne := upperMeasure_ne_lowerMeasure_of_regionA hα hA
  exact hne ((eq_globalMeasure_of_mem_regionTildeD (by linarith) hD
    (ergodic_upperMeasure (by linarith) β σ).toMeasurePreserving (upperMeasure_map_snd α β σ)).trans
    (eq_globalMeasure_of_mem_regionTildeD (by linarith) hD
      (ergodic_lowerMeasure (by linarith) β σ).toMeasurePreserving
      (lowerMeasure_map_snd α β σ)).symm)

theorem regionTildeD_inter_regionA_eq_empty {α : ℝ} (hα : 1 < α) :
    regionTildeD α ∩ regionA α = ∅ :=
  (disjoint_regionTildeD_regionA hα).inter_eq

/-! ### Section 3: Hausdorff continuity on $(S^- \cup S^+) \setminus \mathrm{A}$
vs. non-extendability into $\mathrm{D}$ (`line 384`) -/

/-- On $(S^- \cup S^+) \setminus \mathrm{A}$, $\mathcal{A}_{\beta,\sigma}$ is compact and
nonempty. -/
noncomputable def globalAttrCompactsOnS {α : ℝ} (hα : 1 < α)
    (p : ((regionSMinus α ∪ regionSPlus α) \ regionA α : Set (ℝ × ℝ))) :
    TopologicalSpace.NonemptyCompacts (ℝ × Circle2Pi) :=
  ⟨⟨globalAttr α p.1.1 p.1.2, isCompact_globalAttr (by linarith) p.1.1 p.1.2⟩, by
    have hne : (globalAttr α p.1.1 p.1.2).Nonempty := by
      rcases p.2.1 with hM | hP
      · rw [(globalMeasure_and_globalAttr_eq_lower_of_regionSMinus_sdiff hα ⟨hM, p.2.2⟩).2.2]
        exact (isInvariantSet_lowerAttr hα hM).1
      · rw [globalAttr_eq_upperAttr hα hP]
        exact (isInvariantSet_upperAttr hα hP).1
    exact hne⟩

lemma coe_globalAttrCompactsOnS {α : ℝ} (hα : 1 < α)
    (p : ((regionSMinus α ∪ regionSPlus α) \ regionA α : Set (ℝ × ℝ))) :
    (globalAttrCompactsOnS hα p : Set (ℝ × Circle2Pi)) = globalAttr α p.1.1 p.1.2 := by
  rfl

/-- Over $(\beta, \sigma) \in (S^- \cup S^+) \setminus \mathrm{A}$, the attractor
$\mathcal{A}_{\beta,\sigma}$ depends continuously on $(\beta, \sigma)$ in Hausdorff distance
(Section 3.1, line 384). -/
theorem continuous_globalAttrCompactsOnS {α : ℝ} (hα : 1 < α) :
    Continuous (globalAttrCompactsOnS hα) := by
  rw [continuous_iff_continuousAt]
  intro ⟨⟨β₀, σ₀⟩, hp₀⟩
  rcases hp₀.1 with hM₀ | hP₀
  · have hopen_compl : IsOpen ((regionSPlus α)ᶜ) := (isClosed_regionSPlus α).isOpen_compl
    have hmem_compl : (β₀, σ₀) ∈ (regionSPlus α)ᶜ := fun hP ↦ hp₀.2 ⟨hP, hM₀⟩
    have hnhds : Subtype.val ⁻¹' (regionSPlus α)ᶜ ∈ 𝓝 (⟨(β₀, σ₀), hp₀⟩ :
        ((regionSMinus α ∪ regionSPlus α) \ regionA α : Set (ℝ × ℝ))) :=
      (hopen_compl.preimage continuous_subtype_val).mem_nhds hmem_compl
    have hcont_at : ContinuousAt (fun q : regionSMinus α ↦ lowerAttrCompacts hα q)
        ⟨(β₀, σ₀), hM₀⟩ := (continuous_lowerAttrCompacts hα).continuousAt
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_at ε hε
    filter_upwards [hnhds, Metric.ball_mem_nhds (⟨(β₀, σ₀), hp₀⟩ :
        ((regionSMinus α ∪ regionSPlus α) \ regionA α : Set (ℝ × ℝ))) hδ] with
      q hq_compl hq_ball
    have hqM : q.1 ∈ regionSMinus α := by
      rcases q.2.1 with hM | hP
      · exact hM
      · exact absurd hP hq_compl
    have hEq_q : globalAttrCompactsOnS hα q = lowerAttrCompacts hα ⟨q.1, hqM⟩ := by
      ext z
      have hG := (globalMeasure_and_globalAttr_eq_lower_of_regionSMinus_sdiff hα ⟨hqM, q.2.2⟩).2.2
      simp only [coe_globalAttrCompactsOnS, hG, coe_lowerAttrCompacts]
    have hEq_0 : globalAttrCompactsOnS hα ⟨(β₀, σ₀), hp₀⟩ =
        lowerAttrCompacts hα ⟨(β₀, σ₀), hM₀⟩ := by
      ext z
      have hG := (globalMeasure_and_globalAttr_eq_lower_of_regionSMinus_sdiff hα ⟨hM₀, hp₀.2⟩).2.2
      simp only [coe_globalAttrCompactsOnS, hG, coe_lowerAttrCompacts]
    rw [hEq_q, hEq_0]
    exact hball hq_ball
  · have hopen_compl : IsOpen ((regionSMinus α)ᶜ) := (isClosed_regionSMinus α).isOpen_compl
    have hmem_compl : (β₀, σ₀) ∈ (regionSMinus α)ᶜ := fun hM ↦ hp₀.2 ⟨hP₀, hM⟩
    have hnhds : Subtype.val ⁻¹' (regionSMinus α)ᶜ ∈ 𝓝 (⟨(β₀, σ₀), hp₀⟩ :
        ((regionSMinus α ∪ regionSPlus α) \ regionA α : Set (ℝ × ℝ))) :=
      (hopen_compl.preimage continuous_subtype_val).mem_nhds hmem_compl
    have hcont_at : ContinuousAt (fun q : regionSPlus α ↦ upperAttrCompacts hα q)
        ⟨(β₀, σ₀), hP₀⟩ := (continuous_upperAttrCompacts hα).continuousAt
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_at ε hε
    filter_upwards [hnhds, Metric.ball_mem_nhds (⟨(β₀, σ₀), hp₀⟩ :
        ((regionSMinus α ∪ regionSPlus α) \ regionA α : Set (ℝ × ℝ))) hδ] with
      q hq_compl hq_ball
    have hqP : q.1 ∈ regionSPlus α := by
      rcases q.2.1 with hM | hP
      · exact absurd hM hq_compl
      · exact hP
    have hEq_q : globalAttrCompactsOnS hα q = upperAttrCompacts hα ⟨q.1, hqP⟩ := by
      ext z
      simp [coe_globalAttrCompactsOnS, globalAttr_eq_upperAttr hα hqP]
    have hEq_0 : globalAttrCompactsOnS hα ⟨(β₀, σ₀), hp₀⟩ =
        upperAttrCompacts hα ⟨(β₀, σ₀), hP₀⟩ := by
      ext z
      simp [coe_globalAttrCompactsOnS, globalAttr_eq_upperAttr hα hP₀]
    rw [hEq_q, hEq_0]
    exact hball hq_ball

/-- **Crisis Hausdorff discontinuity (Section 3.1, line 384)**: for any $\alpha > 1$, there exists
a point $(\beta_0, \sigma_0) \in \mathrm{C}^+ \subseteq (S^- \cup S^+) \setminus \mathrm{A}$
and a sequence $(\beta_n, \sigma_n) \in \mathrm{D}$ converging to $(\beta_0, \sigma_0)$ such that
for EVERY $G_{\beta_n,\sigma_n}$-invariant probability measure $\mu_n$ with $\theta$-marginal
$\mathbb{P}$, the Hausdorff distance between $\mathrm{supp}(\mu_n)$ (so in particular
$\mathcal{A}_{\beta_n,\sigma_n}$ when $(\beta_n, \sigma_n) \in \tilde{\mathrm{D}}$) and
$\mathcal{A}_{\beta_0,\sigma_0} = \mathcal{A}^+_{\beta_0,\sigma_0}$ stays bounded below by
$2 x^* > 0$. Thus $(\beta, \sigma) \mapsto \mathcal{A}_{\beta,\sigma}$ cannot extend
Hausdorff-continuously from $(S^- \cup S^+) \setminus \mathrm{A}$ into $\mathrm{D}$. -/
theorem not_hausdorff_continuous_extension_into_regionD {α : ℝ} (hα : 1 < α) :
    ∃ p₀ ∈ (regionSMinus α ∪ regionSPlus α) \ regionA α,
      ∃ pₙ : ℕ → ℝ × ℝ,
        (∀ n : ℕ, pₙ n ∈ regionD α) ∧
        Tendsto pₙ atTop (𝓝 p₀) ∧
        ∀ n : ℕ, ∀ μ : ProbabilityMeasure (ℝ × Circle2Pi),
          MeasurePreserving (skewMap α (pₙ n).1 (pₙ n).2)
            (μ : Measure (ℝ × Circle2Pi)) (μ : Measure (ℝ × Circle2Pi)) →
          (μ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure →
          2 * critPt α ≤
            Metric.hausdorffDist (μ : Measure (ℝ × Circle2Pi)).support
              (globalAttr α p₀.1 p₀.2) := by
  let b : ℝ := critParam α
  have hb : 0 < b := critParam_pos hα
  let p₀ : ℝ × ℝ := (b, 2 * b)
  have hp₀_S : p₀ ∈ (regionSMinus α ∪ regionSPlus α) \ regionA α := by
    refine ⟨Or.inr (mem_regionSPlus_iff.mpr ⟨by linarith, by linarith⟩), fun hA ↦ ?_⟩
    have := (mem_regionA_iff.mp hA).2.2
    linarith
  let pₙ : ℕ → ℝ × ℝ := fun n ↦ (b - ((n : ℝ) + 1)⁻¹ * (b / 2), 2 * b + ((n : ℝ) + 1)⁻¹ * (b / 2))
  have hpₙ_D (n : ℕ) : pₙ n ∈ regionD α := by
    have hinv_pos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [mem_regionD_iff]
    refine ⟨by positivity, ?_, ?_⟩
    · dsimp [pₙ]
      nlinarith
    · dsimp [pₙ]
      linarith
  have hpₙ_lim : Tendsto pₙ atTop (𝓝 p₀) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ b - ((n : ℝ) + 1)⁻¹ * (b / 2)) atTop (𝓝 b) := by
      simpa using (tendsto_const_nhds (x := b)).sub (hinv.mul_const (b / 2))
    have h2 : Tendsto (fun n : ℕ ↦ 2 * b + ((n : ℝ) + 1)⁻¹ * (b / 2)) atTop (𝓝 (2 * b)) := by
      simpa using (tendsto_const_nhds (x := 2 * b)).add (hinv.mul_const (b / 2))
    exact h1.prodMk_nhds h2
  refine ⟨p₀, hp₀_S, pₙ, hpₙ_D, hpₙ_lim, fun n μ hmp hmarg ↦ ?_⟩
  have hpt : (unforcedAttrMinus α ((pₙ n).1 - (pₙ n).2), circlePi) ∈
      (μ : Measure (ℝ × Circle2Pi)).support :=
    (mem_support_endpoints_of_mem_regionD hα (hpₙ_D n) hmp hmarg).1
  have hle_neg : unforcedAttrMinus α ((pₙ n).1 - (pₙ n).2) ≤ -critPt α :=
    unforcedAttrMinus_le_neg_critPt hα _
  have hsupp_bnd : Bornology.IsBounded ((μ : Measure (ℝ × Circle2Pi)).support) :=
    (isCompact_support_of_measurePreserving (by linarith) hmp).isBounded
  have hA_bnd : Bornology.IsBounded (globalAttr α p₀.1 p₀.2) :=
    (isCompact_globalAttr (by linarith) p₀.1 p₀.2).isBounded
  have hA_ne : (globalAttr α p₀.1 p₀.2).Nonempty := by
    rw [globalAttr_eq_upperAttr hα (mem_regionSPlus_iff.mpr ⟨by linarith, by linarith⟩)]
    exact (isInvariantSet_upperAttr hα (mem_regionSPlus_iff.mpr ⟨by linarith, by linarith⟩)).1
  have hfin : Metric.hausdorffEDist (μ : Measure (ℝ × Circle2Pi)).support
      (globalAttr α p₀.1 p₀.2) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨_, hpt⟩ hA_ne hsupp_bnd hA_bnd
  have hinf_ge : 2 * critPt α ≤
      Metric.infDist (unforcedAttrMinus α ((pₙ n).1 - (pₙ n).2), circlePi)
        (globalAttr α p₀.1 p₀.2) := by
    refine (Metric.le_infDist hA_ne).mpr fun q hq ↦ ?_
    rw [globalAttr_eq_upperAttr hα (mem_regionSPlus_iff.mpr ⟨by linarith, by linarith⟩)] at hq
    have hq_ge : critPt α ≤ q.1 :=
      (critPt_le_unforcedAttrPlus hα (p₀.1 - p₀.2)).trans
        (upperAttr_subset_Icc_prod_univ hα
          (mem_regionSPlus_iff.mpr ⟨by linarith, by linarith⟩) hq).1.1
    have hdiff : 2 * critPt α ≤ |unforcedAttrMinus α ((pₙ n).1 - (pₙ n).2) - q.1| := by
      have hcrit := critPt_pos hα
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    exact hdiff.trans (by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _)
  exact hinf_ge.trans (Metric.infDist_le_hausdorffDist_of_mem hpt hfin)

/-- In particular, NO function `F : paramSpace → NonemptyCompacts (ℝ × Circle2Pi)` agreeing with
`globalAttr` on `(S^- ∪ S^+) \ A` and assigning any `skewMap`-invariant `circleProbMeasure`-marginal
support on `D` can be continuous at all points of `(S^- ∪ S^+) \ A` (e.g. `F` cannot extend
continuously from `(S^- ∪ S^+) \ A` into `D`). -/
theorem not_continuousOn_any_invariant_attractor_extension {α : ℝ} (hα : 1 < α)
    (F : paramSpace → TopologicalSpace.NonemptyCompacts (ℝ × Circle2Pi))
    (hS : ∀ p : paramSpace, p.1 ∈ (regionSMinus α ∪ regionSPlus α) \ regionA α →
      (F p : Set (ℝ × Circle2Pi)) = globalAttr α p.1.1 p.1.2)
    (hD : ∀ p : paramSpace, p.1 ∈ regionD α →
      ∃ μ : ProbabilityMeasure (ℝ × Circle2Pi),
        MeasurePreserving (skewMap α p.1.1 p.1.2)
          (μ : Measure (ℝ × Circle2Pi)) (μ : Measure (ℝ × Circle2Pi)) ∧
        (μ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure ∧
        (F p : Set (ℝ × Circle2Pi)) = (μ : Measure (ℝ × Circle2Pi)).support) :
    ¬ Continuous F := by
  intro hF
  obtain ⟨p₀, hp₀, pₙ, hpₙ_D, hpₙ_lim, hdist⟩ :=
    not_hausdorff_continuous_extension_into_regionD hα
  have hp₀_ps : p₀ ∈ paramSpace := by
    rcases hp₀.1 with hM | hP
    · exact mem_paramSpace_iff.mpr hM.1
    · exact mem_paramSpace_iff.mpr hP.1
  have hpₙ_ps (n : ℕ) : pₙ n ∈ paramSpace := mem_paramSpace_iff.mpr (mem_regionD_iff.mp (hpₙ_D n)).1
  have hlim_sub : Tendsto (fun n : ℕ ↦ (⟨pₙ n, hpₙ_ps n⟩ : paramSpace)) atTop
      (𝓝 ⟨p₀, hp₀_ps⟩) :=
    tendsto_subtype_rng.mpr hpₙ_lim
  have hF_lim : Tendsto (fun n : ℕ ↦ dist (F ⟨pₙ n, hpₙ_ps n⟩) (F ⟨p₀, hp₀_ps⟩)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp ((hF.continuousAt (x := ⟨p₀, hp₀_ps⟩)).tendsto.comp hlim_sub)
  have h2le : ∀ n : ℕ, 2 * critPt α ≤ dist (F ⟨pₙ n, hpₙ_ps n⟩) (F ⟨p₀, hp₀_ps⟩) := fun n ↦ by
    obtain ⟨μ, hmp, hmarg, hsupp⟩ := hD ⟨pₙ n, hpₙ_ps n⟩ (hpₙ_D n)
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, hsupp, hS ⟨p₀, hp₀_ps⟩ hp₀]
    exact hdist n μ hmp hmarg
  linarith [critPt_pos hα, le_of_tendsto_of_tendsto tendsto_const_nhds hF_lim
    (Eventually.of_forall h2le)]

/-! ### Section 4: Equivalence of the Section 3.1 conjecture & conditional weak continuity
(`lines 382–384`) -/

/-- Exact equivalence stated in Section 3.1 (`rethinkingnoise.tex:382–384`):
$\mathrm{D} \subseteq \tilde{\mathrm{D}}_{\lambda < 0}$ if and only if
$\tilde{\mathrm{D}} = (\mathbb{R} \times [0, \infty)) \setminus \mathrm{A}$ and
$\tilde{\mathrm{D}}_{\lambda < 0} = (\mathbb{R} \times [0, \infty)) \setminus \mathrm{A}$. -/
theorem regionD_subset_regionTildeDNeg_iff {α : ℝ} (hα : 1 < α) :
    regionD α ⊆ regionTildeDNeg α ↔
      regionTildeD α = paramSpace \ regionA α ∧
        regionTildeDNeg α = paramSpace \ regionA α := by
  have hdisj := disjoint_regionTildeD_regionA hα
  have hsubS := regionS_union_sdiff_regionA_subset_regionTildeDNeg hα
  constructor
  · intro hD
    have hsub_neg : paramSpace \ regionA α ⊆ regionTildeDNeg α := by
      intro p ⟨hp, hnotA⟩
      have hpart := partition_paramSpace α
      have hp_mem : p ∈ regionA α ∪ regionBMinus α ∪ regionCMinus α ∪ regionD α ∪
          regionCPlus α ∪ regionBPlus α := by
        rw [hpart]; exact hp
      rcases hp_mem with (((((hA | hBM) | hCM) | hD') | hCP) | hBP)
      · exact absurd hA hnotA
      · exact hsubS ⟨Or.inl (mem_regionSMinus_iff.mpr ⟨hBM.1, by linarith [critParam_pos hα,
          (mem_regionBMinus_iff.mp hBM).2]⟩), hnotA⟩
      · exact hsubS ⟨Or.inl (mem_regionCMinus_iff.mp hCM |> fun h ↦ ⟨h.1, h.2.2.2⟩), hnotA⟩
      · exact hD hD'
      · exact hsubS ⟨Or.inr (mem_regionCPlus_iff.mp hCP |> fun h ↦ ⟨h.1, h.2.1⟩), hnotA⟩
      · exact hsubS ⟨Or.inr (mem_regionSPlus_iff.mpr ⟨hBP.1, by linarith [critParam_pos hα,
          (mem_regionBPlus_iff.mp hBP).2]⟩), hnotA⟩
    have hsub_tilde : regionTildeD α ⊆ paramSpace \ regionA α := fun p hp ↦
      ⟨regionTildeD_subset_paramSpace α hp, Set.disjoint_left.mp hdisj hp⟩
    exact ⟨Subset.antisymm hsub_tilde (hsub_neg.trans (regionTildeDNeg_subset_regionTildeD α)),
      Subset.antisymm ((regionTildeDNeg_subset_regionTildeD α).trans hsub_tilde) hsub_neg⟩
  · rintro ⟨_, heq_neg⟩ p hp
    rw [heq_neg]
    exact ⟨mem_paramSpace_iff.mpr (mem_regionD_iff.mp hp).1,
      Set.disjoint_left.mp (disjoint_regionA_regionD α).symm hp⟩

/-- Conditional weak continuity of $\mu_{\beta,\sigma}$ throughout
$(\mathbb{R} \times [0, \infty)) \setminus \mathrm{A}$ under the conjecture
$\mathrm{D} \subseteq \tilde{\mathrm{D}}_{\lambda < 0}$ (`rethinkingnoise.tex:384`). -/
theorem continuousOn_globalMeasure_paramSpace_sdiff_regionA_of_subset {α : ℝ} (hα : 1 < α)
    (hconj : regionD α ⊆ regionTildeDNeg α) :
    ContinuousOn (fun p : ℝ × ℝ ↦ globalMeasure α p.1 p.2) (paramSpace \ regionA α) := by
  have heq := ((regionD_subset_regionTildeDNeg_iff hα).mp hconj).1
  rw [← heq]
  exact continuousOn_globalMeasure (by linarith)

/-! ### Section 5: Joint non-vacuity checks on $\alpha = 2$, $\sigma > 0$ dynamics -/

/-- Non-degenerate intended-domain witness in $\mathrm{int}(\mathrm{A})$ ($\alpha = 2$, $\beta = 0$,
$\sigma = 0.24 > 0$): bistable local attractors with negative LEs, chaotic saddle edge state with
positive LE, disjoint open basins, and exact shared boundary $\mathcal{C}_{0, 0.24}$. -/
theorem witness_alphaTwo_regionA :
    let α : ℝ := 2
    let p : paramSpace := ⟨(0, 0.24), by norm_num⟩
    p ∈ interior (Subtype.val ⁻¹' regionA α : Set paramSpace) ∧
      IsLocalAttractor (skewMap α 0 0.24) (upperAttr α 0 0.24) ∧
      IsLocalAttractor (skewMap α 0 0.24) (lowerAttr α 0 0.24) ∧
      fiberLE α (upperMeasure α 0 0.24) < 0 ∧
      fiberLE α (lowerMeasure α 0 0.24) < 0 ∧
      0 < fiberLE α (repellerMeasure α 0 0.24) ∧
      repellerSet α 0 0.24 ∩ upperAttr α 0 0.24 = ∅ ∧
      frontier (basinOfAttraction (skewMap α 0 0.24) (upperAttr α 0 0.24)) =
        repellerSet α 0 0.24 ∧
      IsPhysicalMeasure (skewMap α 0 0.24) (upperMeasure α 0 0.24) := by
  have h2 : (1 : ℝ) < 2 := one_lt_two
  have hc_gt : (0.57 : ℝ) < critParam 2 := by
    rw [critParam_two]
    linarith [Real.pi_gt_d6]
  have hpA : ((0 : ℝ), (0.24 : ℝ)) ∈ regionA 2 :=
    mem_regionA_iff.mpr ⟨by norm_num, by linarith, by linarith⟩
  have hne1 : ((0 : ℝ), (0.24 : ℝ)) ≠ (-critParam 2, (0 : ℝ)) := fun heq ↦ by
    have : (0.24 : ℝ) = 0 := congrArg Prod.snd heq
    norm_num at this
  have hne2 : ((0 : ℝ), (0.24 : ℝ)) ≠ (critParam 2, (0 : ℝ)) := fun heq ↦ by
    have : (0.24 : ℝ) = 0 := congrArg Prod.snd heq
    norm_num at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [interior_subtype_regionA_eq]
    exact ⟨by linarith, by linarith⟩
  · exact isLocalAttractor_upperAttr h2 (by norm_num) (by linarith)
  · exact isLocalAttractor_lowerAttr h2 (by norm_num) (by linarith)
  · exact fiberLE_upperMeasure_neg h2 (regionA_def 2 ▸ hpA).1 hne1
  · exact fiberLE_lowerMeasure_neg h2 (regionA_def 2 ▸ hpA).2 hne2
  · exact fiberLE_repellerMeasure_pos h2 hpA hne1 hne2
  · exact repellerSet_inter_upperAttr_eq_empty h2 hpA (by linarith)
  · exact frontier_basinOfAttraction_upperAttr_eq_repellerSet h2 hpA
  · exact isPhysicalMeasure_upperMeasure h2 (regionA_def 2 ▸ hpA).1

/-- Non-degenerate intended-domain witness in $\mathrm{C}^+ \subseteq S^+ \setminus \mathrm{A}$
($\alpha = 2$, $\beta = 0.5$, $\sigma = 0.5$): unique invariant measure with $\theta$-marginal
$\mathbb{P}$, full-measure basin, negative LE, and membership in $\tilde{\mathrm{D}}_{\lambda < 0}$.
-/
theorem witness_alphaTwo_regionCPlus :
    let α : ℝ := 2
    ((0.5 : ℝ), (0.5 : ℝ)) ∈ regionCPlus α ∧
      ((0.5 : ℝ), (0.5 : ℝ)) ∈ regionTildeDNeg α ∧
      IsLocalAttractor (skewMap α 0.5 0.5) (upperAttr α 0.5 0.5) ∧
      ((volume : Measure ℝ).prod circleProbMeasure)
        (basinOfAttraction (skewMap α 0.5 0.5) (upperAttr α 0.5 0.5))ᶜ = 0 ∧
      fiberLE α (upperMeasure α 0.5 0.5) < 0 := by
  have h2 : (1 : ℝ) < 2 := one_lt_two
  have hc_gt : (0.57 : ℝ) < critParam 2 := by rw [critParam_two]; linarith [Real.pi_gt_d6]
  have hc_lt : critParam 2 < (0.58 : ℝ) := by rw [critParam_two]; linarith [Real.pi_lt_d6]
  have hpC : ((0.5 : ℝ), (0.5 : ℝ)) ∈ regionCPlus 2 :=
    mem_regionCPlus_iff.mpr ⟨by norm_num, by linarith, by linarith, by linarith⟩
  have hpS : ((0.5 : ℝ), (0.5 : ℝ)) ∈ regionSPlus 2 \ regionA 2 := by
    rw [regionSPlus_sdiff_regionA_eq h2]
    exact Or.inl hpC
  have hne : ((0.5 : ℝ), (0.5 : ℝ)) ≠ (-critParam 2, (0 : ℝ)) := fun heq ↦ by
    have : (0.5 : ℝ) = 0 := congrArg Prod.snd heq
    norm_num at this
  refine ⟨hpC, regionS_union_sdiff_regionA_subset_regionTildeDNeg h2 ⟨Or.inr hpS.1, hpS.2⟩,
    isLocalAttractor_upperAttr h2 (by norm_num) (by linarith),
    prod_circleProbMeasure_compl_basinOfAttraction_upperAttr_eq_zero_of_regionCPlus h2 hpC,
    fiberLE_upperMeasure_neg h2 hpS.1 hne⟩

/-- Non-degenerate intended-domain witnesses on $L^- \setminus \{(-\beta^*, 0)\}$,
$\mathrm{B}^+$, and $\mathrm{D}$ at $\alpha = 2, \sigma > 0$. -/
theorem witness_alphaTwo_segLMinus_regionBPlus_regionD :
    let α : ℝ := 2
    ((-critParam α + 0.1, (0.1 : ℝ)) ∈ segLMinus α ∧
      repellerSet α (-critParam α + 0.1) 0.1 ∩ upperAttr α (-critParam α + 0.1) 0.1 =
        {(critPt α, circlePi)}) ∧
      ((2 : ℝ), (0.5 : ℝ)) ∈ regionBPlus α ∧
      IsGlobalAttractor (skewMap α 2 0.5) (upperAttr α 2 0.5) ∧
      ((0 : ℝ), (1 : ℝ)) ∈ regionD α ∧
      IsPosInvariantSet (skewMap α 0 1)
        (Set.Icc (unforcedAttrMinus α (-1)) (unforcedAttrPlus α 1) ×ˢ Set.univ) := by
  have h2 : (1 : ℝ) < 2 := one_lt_two
  have hc_gt : (0.57 : ℝ) < critParam 2 := by rw [critParam_two]; linarith [Real.pi_gt_d6]
  have hc_lt : critParam 2 < (0.58 : ℝ) := by rw [critParam_two]; linarith [Real.pi_lt_d6]
  have hpL : (-critParam 2 + 0.1, (0.1 : ℝ)) ∈ segLMinus 2 :=
    mem_segLMinus_iff.mpr ⟨by norm_num, by ring, by linarith⟩
  have hpB : ((2 : ℝ), (0.5 : ℝ)) ∈ regionBPlus 2 :=
    mem_regionBPlus_iff.mpr ⟨by norm_num, by linarith⟩
  have hpD : ((0 : ℝ), (1 : ℝ)) ∈ regionD 2 :=
    mem_regionD_iff.mpr ⟨by norm_num, by linarith, by linarith⟩
  have hne : (-critParam 2 + 0.1, (0.1 : ℝ)) ≠ (-critParam 2, (0 : ℝ)) := fun heq ↦ by
    have : (0.1 : ℝ) = 0 := congrArg Prod.snd heq
    norm_num at this
  refine ⟨⟨hpL, repellerSet_inter_upperAttr_eq_singleton_of_segLMinus h2 hpL hne⟩,
    hpB, isGlobalAttractor_upperAttr_of_regionBPlus h2 hpB, hpD, ?_⟩
  simpa using isPosInvariantSet_Icc_attrMinus_attrPlus_of_mem_regionD h2 hpD

end Papers.arxiv_2405_11680
