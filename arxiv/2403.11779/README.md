# Home Spaces and Invariants to Analyze Parameterized Petri Nets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Gerard Memmi, *"Home Spaces and Invariants to Analyze Parameterized Petri Nets"* (`arXiv:2403.11779`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib`, `Cslib` (`Cslib.LTS`), and `CslibFrontier` (`Matrix.not_exists_mulVec_le_iff`).

## Source & Attribution

- **Title**: *Home Spaces and Invariants to Analyze Parameterized Petri Nets*
- **Author(s)**: Gerard Memmi
- **Copyright**: Copyright © 2024 Gerard Memmi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.11779 (`arXiv:2403.11779v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2403_11779` and are exported through [Papers/arxiv_2403_11779.lean](Papers/arxiv_2403_11779/):

- [Defs.lean](Papers/arxiv_2403_11779/Defs.lean): Transition-system reachability, home spaces, home states, sinks, sink SCCs, liveness (`Cslib.LTS`), Petri nets (`PetriNet`, `PetriNet.toLTS`), semiflows (`ℱ`, `ℱ⁺`), sub-semiflows, supports, generating sets, minimality, and extremums (`ι`, `μ`, `ρ`).
- [HomeSpaces.lean](Papers/arxiv_2403_11779/HomeSpaces.lean): Section 5 properties of home spaces, home states, sinks, sink SCCs, liveness, semiflow home spaces, Figure 1 intersection counterexample, and sharp characterization of sink-freeness for home states.
- [Semiflows.lean](Papers/arxiv_2403_11779/Semiflows.lean): Section 3 differential equation, boundedness in `ℱ`, sub-semiflow boundedness, Sifakis's structural-boundedness characterization (via Farkas's Lemma from `CslibFrontier`), enabling thresholds, and support algebra.
- [Decomposition.lean](Papers/arxiv_2403_11779/Decomposition.lean): Section 4 generating-set hierarchy and strictness, `ℚ`-basis extraction, Gordan's Lemma (via Dickson's lemma / `Pi.wellQuasiOrderedLE`), Decomposition over `ℕ` (Theorem 1), Minimal Support (Theorem 2), Decomposition over `ℚ⁺` (Theorem 3), Corollary 1, and Three Extremums (Theorem 4).
- [TinyExample.lean](Papers/arxiv_2403_11779/TinyExample.lean): Section 6.1 parameterized tiny Petri net `TN(k)` (`k > 1` liveness characterization and `k = 1` non-liveness).
- [TelExample.lean](Papers/arxiv_2403_11779/TelExample.lean): Section 6.2 parameterized telecommunication Petri net `TEL(x,y)` (minimal semiflows, home-space refinement chain, liveness, `𝒫₁`, `μ(CLA)`, `μ(CA)`, and counterexample to `𝒫₂` when `x > y > 0`).
- [Tel2Example.lean](Papers/arxiv_2403_11779/Tel2Example.lean): Section 6.2 corrected telecommunication Petri net `TEL2(x,y)` (augmented minimal semiflows `𝒢ℬ₂`, `μ(CLA) = μ(CA) = min(x, y)`, `𝒫₂`, home state, liveness, and `𝒫₁`).

## Statement Mapping (`main.tex`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2403_11779` |
| :--- | :--- |
| §2 Petri net, markings, `RS(PN, A)` (`L315-324`) | `PetriNet`, `PetriNet.toLTS`, `ReachabilitySet` |
| §3 Def. Semiflow, `ℱ`, `ℱ⁺`, Eq. (1)–(2) (`L332-349`) | `PetriNet.IsSemiflow`, `PetriNet.IsPosSemiflow`, `PetriNet.IsSemiflow.dotProduct_eq`, `PetriNet.IsPosSemiflow.dotProduct_eq` |
| §3 Eq. (3) differential (`L364-375`) | `posSupport`, `negSupport`, `support_eq_negSupport_union_posSupport`, `semiflow_differential_eq` |
| §3 Property `prop: boundedness in F` (`L381-385`) | `exists_unbounded_posSupport_iff_negSupport`, `exists_structurallyUnbounded_posSupport_iff_negSupport` |
| §3 Property `prop: boundedness-alg` & Sifakis converse (`L389-399`) | `subSemiflow_dotProduct_le`, `subSemiflow_place_bound_nat`, `subSemiflow_place_bound_rat`, `subSemiflow_structurallyBounded_support`, `structurallyBoundedNet_iff_exists_pos_subSemiflow` |
| §3 Corollary `prop: bound-for-support` (`L404-409`) | `PetriNet.minSemiflowBound`, `PetriNet.minSemiflowBound_isLeast`, `marking_le_minSemiflowBound` |
| §3 Property `prop: enabling-threshold` (`L420-425`) | `not_enabled_of_lt_enablingThreshold` |
| §3 Property `prop: support-plus-union` (`L429-436`) | `support_add_eq_union`, `support_smul_int_eq`, `support_smul_nat_eq` |
| §4 Def. `def: FG`, hierarchy & `ℚ`-basis (`L458-482`) | `PetriNet.IsGeneratingSetOver`, `isGeneratingSetOver_nnrat_of_nat`, `isGeneratingSetOver_rat_of_nnrat`, `exists_generatingSetOver_nnrat_not_nat`, `exists_generatingSetOver_rat_not_nnrat`, `exists_basis_generatingSetOver_rat` |
| §4 Lemma `lem: Gordan` (`L487-490`) | `gordan_lemma` |
| §4 Def. minimal support & minimal semiflow (`L498-505`) | `PetriNet.IsMinimalSupport`, `PetriNet.IsMinimalSemiflow` |
| §4 Theorem `th: over N` (`L525-531`) | `isMinimalSemiflow_iff_mem_every_nat_generatingSet`, `minimalSemiflows_finite_and_generatingSet` |
| §4 Theorem `th: min support` (`L570-577`) | `minimalSupport_unique_minimalSemiflow`, `minimalSupport_singleton_generates_nnrat`, `minimalSupport_singleton_generates_rat` |
| §4 Theorem `th: decomp` (`L583-591`) | `support_decomp_over_nnrat` |
| §4 Def. & Theorem `th: bounds` (`L598-626`) | `PetriNet.semiflowIntersection`, `PetriNet.minSemiflowBound`, `PetriNet.maxSemiflowSupport`, `semiflowIntersection_eq_biInter_generatingSet`, `minSemiflowBound_isLeast_generatingSet`, `minSemiflowBound_eq_finsetMin_generatingSet`, `maxSemiflowSupport_eq_biUnion_generatingSet`, `maxSemiflowSupport_eq_support_sum_generatingSet`, `maxSemiflowSupport_isGreatest` |
| §5 Def. `def: homespace` & basic remarks (`L709-724`) | `IsHomeSpace`, `IsWellStructuredHomeSpace`, `isHomeSpace_iff_subset_backReachability`, `inter_reachabilitySet_nonempty_of_isHomeSpace`, `isHomeSpace_of_isWellStructured`, `isWellStructured_of_reachabilitySet_eq_univ` |
| §5 Def. `def: home state` (`L726-730`) | `IsHomeState` |
| §5 Property `prop: inter-home` & Fig. 1 (`L740-754`) | `isHomeSpace_superset`, `isHomeSpace_subset_init`, `isHomeSpace_union`, `fig1LTS`, `exists_homeSpace_inter_not_homeSpace` |
| §5 Property sinks & sink SCCs (`L757-760`) | `sink_mem_of_isHomeSpace`, `isSinkSCC_singleton_of_isSink`, `sinkSCC_inter_nonempty_of_isHomeSpace` |
| §5 Property `home-state` (`L764-773`) | `isHomeState_tfae`, `isStronglyConnectedOn_iff_generatedBy`, `no_sink_of_isHomeState_of_not_isSink`, `no_sink_of_isHomeState_of_nontrivial`, `exists_isHomeState_and_isSink` |
| §5 Property `Dom(t)`, `Im(t)`, liveness (`L782-787`) | `isLiveTransition_iff_dom_isHomeSpace`, `im_isHomeSpace_of_dom_isHomeSpace` |
| §5 Property `prop: home-state-liveness` (`L790-799`) | `isLiveTransition_of_enabled_of_isHomeState`, `isLiveTransition_iff_appearsInLRG_of_isHomeState` |
| §5 Property `prop: inter-home-spaces` (`L807-813`) | `semiflowHomeSpace_smul`, `semiflowHomeSpace_inter_subset_linearComb`, `semiflowHomeSpace_isHomeSpace`, `semiflowHomeSpace_inter_isHomeSpace` |
| §6.1 Tiny example `TN(k)` (`L844-890`) | `tnNet`, `tnSemiflow`, `tnSemiflow_isMinimal`, `tnSemiflow_isGeneratingSet_nat`, `tnNet_structurallyBounded`, `tnNet_dead_of_lt`, `tnNet_isLive_iff`, `tnNet_not_isLive_iff`, `tnNet_one_no_live_transition` |
| §6.2 Telecom examples `TEL(x,y)` & `TEL2(x,y)` (`L891-1023`) | `telNet`, `telGB₁`, `telGB₁_isGeneratingSet_nat`, `telNet_isMinimalSemiflow_iff`, `telGB₁_minimalSupports`, `telNet_init_isHomeState`, `telNet_isLive`, `telNet_propP1`, `telNet_mu_CLA`, `telNet_CLA_le_min`, `telNet_mu_CA`, `telNet_CA_le_x`, `telNet_CA_eq_x_reachable`, `telNet_not_propP2_of_gt`, `tel2Net`, `tel2GB₂`, `tel2GB₂_isGeneratingSet_nat`, `tel2Net_isMinimalSemiflow_iff`, `tel2GB₂_minimalSupports`, `tel2Net_mu_CLA`, `tel2Net_mu_CA`, `tel2Net_propP2`, `tel2Net_init_isHomeState`, `tel2Net_isLive`, `tel2Net_propP1` |

## Formalization Notes

1. **Parenthetical "(then there is no sink)" in Property `\label{home-state}` (`main.tex:769`, `arXiv:2403.11779`)**:
   Under Definition `\label{def: home state}` (`main.tex:726-730`), a transition system or Petri net whose initial state `q₀` has no outgoing transitions satisfies `IsHomeState` (since `RS(M, {q₀}) = {q₀}` is trivially strongly connected) even though `q₀` itself is a sink. The formalization proves the three-way equivalence `isHomeState_tfae` unconditionally, commits the 1-state Petri net counterexample `Papers.arxiv_2403_11779.exists_isHomeState_and_isSink` under standard Lean axioms, and proves the sharp sink-freeness results `no_sink_of_isHomeState_of_not_isSink` (when `¬ IsSink lts q₀`) and `no_sink_of_isHomeState_of_nontrivial` (when `(ReachabilitySet lts {q₀}).Nontrivial`).

2. **Largest semiflow support `ρ` (`main.tex:605, 623`)**:
   Whenever `ℱ⁺` contains a nonzero semiflow, `ℱ⁺` is infinite, so the formal sum notation `‖∑_{f ∈ ℱ⁺} f‖` denotes the union `ρ = ⋃_{f ∈ ℱ⁺} ‖f‖` (`PetriNet.maxSemiflowSupport`). Theorem 4 (`maxSemiflowSupport_eq_biUnion_generatingSet`, `maxSemiflowSupport_eq_support_sum_generatingSet`, and `maxSemiflowSupport_isGreatest`) proves that for every finite generating set `E` over `ℚ` (or `ℚ≥0`, `ℕ`), `ρ = ⋃_{e ∈ E} ‖e‖ = ‖∑_{e ∈ E} e‖`, which is itself the support of a semiflow in `ℱ⁺` and the greatest support among all positive semiflows.

3. **Unbundled figure assets and `TEL(x,y)` / `TEL2(x,y)` reconstruction (`main.tex:747-754, 925-938, 993-1000`)**:
   The staged source directory contains `main.tex` without the five figure image files (`RG-interHS.png`, `tiny4.png`, `Mame.png`, `tableau-telco-wla.png`, `Mame2.png`):
   - `TN(k)` (`tiny4.png`) is fully defined in text (`main.tex:846-850`).
   - For Figure 1 (`RG-interHS.png`), `fig1LTS` is an explicit 8-state LTS on `Fin 8` verified to satisfy every assertion in `main.tex:744-754`.
   - For `TEL(x,y)` (`Mame.png`) and `TEL2(x,y)` (`Mame2.png`), all nine transitions `t₁..t₉` are reconstructed from the behavioral prose (`main.tex:910-919`), the minimal semiflows `f₁..f₄` (`main.tex:930-934, 998`), and the explicit firing sequences `σ₁, σ₂, σ₃, σ₄, σ_z` (`main.tex:974-1002`), with `t₃ : CLA + F → LA + R` modeling caller hangup from `CLA` upon receiving `F` (sending `R` and returning directly to `LA` without waiting in `WLA`). The caption text `$f_1(p)=0$` for places outside `{A, CA, WA}` on `main.tex:998, 1018` is read as `$f_4(p)=0$`.

4. **Relaxed hypotheses on generalized statements**:
   - `not_enabled_of_lt_enablingThreshold` (`main.tex:420-425`) omits the redundant assumption `f ≠ 0`, which follows directly from `fᵀ q₀ < fᵀ Pre(·, t)`.
   - `telNet_init_isHomeState`, `telNet_propP1`, `tel2Net_init_isHomeState`, and `tel2Net_propP1` require only `0 < y` (they also hold for `x = 0`), while `telNet_isLive` and `tel2Net_isLive` require both `0 < x` and `0 < y`.
