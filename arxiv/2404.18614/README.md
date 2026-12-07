# A Few Projective Classes of (Non-Hausdorff) Topological Spaces (`arXiv:2404.18614v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jean Goubault-Larrecq, *"A Few Projective Classes of (Non-Hausdorff) Topological Spaces"* (`arXiv:2404.18614v2`).

## Source & Attribution

- **Title**: *A Few Projective Classes of (Non-Hausdorff) Topological Spaces*
- **Author**: Jean Goubault-Larrecq
- **Source**: `arXiv:2404.18614v2` (2024-07-04; originally submitted 2024-04-29), <https://arxiv.org/abs/2404.18614> (compiled source `projlim.tex`)
- **Copyright & License**: Original paper copyright (c) 2024 Jean Goubault-Larrecq (with Open Access CC-BY notice applied by the author), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties (Section 5 of the legal code).
- **Modifications**: Mathematical definitions, examples, lemmas, propositions, theorems, and corollaries translated and formalized in Lean 4 inside `namespace Papers.arxiv_2404_18614`. No endorsement by the original author is implied.

## Scope

Every formalizable definition, remark, example, lemma, proposition, theorem, and corollary in Sections 1–5 of `arXiv:2404.18614v2` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or open-conjecture hypotheses:

- **Projective and $\omega$-projective classes in arbitrary universes**: Formalized via `ObjectProperty TopCat.{u}` (`IsProjectiveClass`, `IsOmegaProjectiveClass`) and linked to concrete directed inverse limits (`Topology.DirectedInverseLimit`) and `TopCat` limit cones, together with ep-systems in `TopEpCat` (`IsEpSystem`, `isEpSystem_iff_exists_topEpCat`) and their equivalence with projection systems for $T_0$ stages (`isEpSystem_iff_isProjectionSystem_of_t0`).
- **Positive projectivity theorems**:
  - Sober spaces (`isProjectiveClass_soberClass`) and compact sober spaces (`isProjectiveClass_compactSoberClass`, via Steenrod's theorem).
  - Coherent sober spaces (`isProjectiveClass_coherentSoberClass`) and compact coherent sober spaces (`isProjectiveClass_compactCoherentSoberClass`), via the stagewise characterization of compact saturated subsets of sober projective limits (`lemma:limproj:compact`).
  - Locally strongly sober spaces (`isProjectiveClass_locallyStronglySoberClass`) and strongly sober spaces (`isProjectiveClass_stronglySoberClass`).
- **Negative ($\omega$-projectivity refutation) results**:
  - Compact spaces and Noetherian spaces (`not_isOmegaProjectiveClass_compactClass`, `not_isOmegaProjectiveClass_noetherianClass`) via Stone's sequential projective system (`StoneSpace n`).
  - Locally compact, locally compact sober, stably locally compact, locally compact Hausdorff, compact locally compact, compact locally compact sober, and stably compact spaces via Baire space $\mathbb{N}^{\mathbb{N}}$ and its topological lifting $(\mathbb{N}^{\mathbb{N}})_\bot$.
  - Coherent spaces and compact coherent spaces (`not_isOmegaProjectiveClass_coherentClass`, `not_isOmegaProjectiveClass_compactCoherentClass`) via Jia's maximal-point space `JiaMaxSpace` and its lifting.
  - Keimel–Lawson weakly Hausdorff spaces, including when combined with compactness and sobriety or with compactness and coherence (and via ep-systems in both regimes), via Knijnenburg's dcpo `KnijnenburgElem` and its projective-system constructions.

## Module Index

| Paper Section / Labels | Lean Module | Contents |
| :--- | :--- | :--- |
| Sections 1–2 | `Papers.arxiv_2404_18614.ProjectiveClasses` | `HasCountableCofinal`, `IsProjectiveClass`, `IsOmegaProjectiveClass`, poset/sequential reductions, `TopEpCat`, `IsEpSystem` and its $T_0$ equivalence with projection systems, open-neighborhood descent on compact sober projective limits, and identity-bonding limits as directed suprema of topologies. |
| Sections 1–2 | `Papers.arxiv_2404_18614.SpaceClasses` | General Hausdorff/embedding product closure criteria and all 31 topological space classes (`ObjectProperty TopCat.{u}`). |
| Section 3 | `Papers.arxiv_2404_18614.StoneBaireExamples` | Stone's sequential inverse system `StoneSpace n`, `Finset`-indexed subproduct projective limits, Baire space `ℕ → ℕ`, and lifted Baire space `TopLift (ℕ → ℕ)`. |
| Section 3 | `Papers.arxiv_2404_18614.SobrietyCompactness` | Projectivity of sober and compact sober spaces, Noetherian equivalences, `TopCat.liftFunctor` limit preservation, and refutations for compact, Noetherian, and all seven locally compact classes. |
| Section 4 | `Papers.arxiv_2404_18614.JiaExample` | Jia's maximal-point space `JiaMaxSpace`, its stage topologies $\tau_n$, its lifting, and failure of coherence. |
| Section 4 | `Papers.arxiv_2404_18614.Coherence` | Sobriety of saturated subspaces, directed open decompositions, projective-limit decomposition of compact saturated subsets, projectivity of (compact) coherent sober spaces, and refutations without sobriety. |
| Section 5 | `Papers.arxiv_2404_18614.KnijnenburgDcpo` | Knijnenburg's dcpo `KnijnenburgElem`, Scott open basis, sobriety, and failure of Keimel–Lawson weak Hausdorffness. |
| Section 5 | `Papers.arxiv_2404_18614.KnijnenburgExample` | Compact sober Keimel–Lawson weakly Hausdorff ep-system `(X_n, e_{mn}, p_{mn})` with limit `KnijnenburgElem`. |
| Section 5 | `Papers.arxiv_2404_18614.KnijnenburgCohExample` | Modified projective system `(X'_n, p_{mn})` of compact coherent Keimel–Lawson weakly Hausdorff stages with limit `KnijnenburgElem`. |
| Section 5 | `Papers.arxiv_2404_18614.KnijnenburgCohEpExample` | Repaired ep-system `(X''_n, e_{mn}, p_{mn})` of compact coherent Keimel–Lawson weakly Hausdorff stages whose limit fails to be Keimel–Lawson weakly Hausdorff. |
| Section 5 | `Papers.arxiv_2404_18614.LocalStrongSobriety` | Projectivity of locally strongly sober and strongly sober spaces, ultrafilter limit-set intersection on projective limits, and refutations for Keimel–Lawson weakly Hausdorff classes without coherence or without sobriety. |

## Formalization Notes

This note records two mathematical discrepancies identified during the formalization of Jean Goubault-Larrecq, *"A Few Projective Classes of (Non-Hausdorff) Topological Spaces"*, `arXiv:2404.18614v2` (`projlim.tex`). (The minor typographical omission in Example 4.1, from `v1` was fixed by the author in `v2` at lines 1003–1004.)

### 1. Compact Subsets with Nonempty Interior in $(\mathbb{N}^{\mathbb{N}})_\bot$ (Section 3, Proof of Corollary 3.6, lines 828–831)

- **Source text (`arXiv:2404.18614v2`, lines 828–831)**:
  > *"The only compact subset $K$ of ${(\nat^\nat)}_\bot$ with non-empty interior is the whole space: all others are included in $\nat^\nat$, and therefore are compact subsets of Baire space."*
- **Discrepancy**: In the lifted topology $X_\bot$, every subset containing $\bot$ is compact (since the only open neighborhood of $\bot$ is $X_\bot$). Taking $K = \{\bot\} \cup \{f \in \mathbb{N}^{\mathbb{N}} \mid f(0) = 0\}$ yields a proper compact subset of $(\mathbb{N}^{\mathbb{N}})_\bot$ whose interior contains $\{f \in \mathbb{N}^{\mathbb{N}} \mid f(0) = 0\}$ and is therefore nonempty.
- **Lean counterexample**: `Papers.arxiv_2404_18614.exists_isCompact_interior_nonempty_ne_univ_topLift_nat_pi` (`Papers/arxiv_2404_18614/StoneBaireExamples.lean`).
- **Repaired statement**: Restricting to compact *saturated* subsets $Q \subseteq (\mathbb{N}^{\mathbb{N}})_\bot$ (which are either $X_\bot$ or images of compact saturated subsets of $\mathbb{N}^{\mathbb{N}}$) recovers the exact dichotomy needed for local compactness: `Papers.arxiv_2404_18614.eq_univ_of_isCompactSaturated_of_interior_nonempty_topLift_nat_pi` (`Papers/arxiv_2404_18614/StoneBaireExamples.lean`), from which Corollary 3.6 (`Papers.arxiv_2404_18614.not_locallyCompactSpace_topLift_nat_pi`) follows directly.

### 2. Ep-System Claim in Example 5.3 (`\label{exa:knijnenburg:coh}`, lines 1225–1230) and Corollary 5.4 (`\label{corl:wH:proj:coh}`, lines 1233–1239)

- **Source text (`arXiv:2404.18614v2`, lines 1225–1239)**:
  > *"With $p_m$, $e_m$, $p_{mn}$, $e_{mn}$ defined as in Example~\ref{exa:knijnenburg:wH}, we check that the spaces $X'_n$ ($n \in \nat$) and the pairs $(e_{mn}, p_{mn})$ with $m \leq n \in \nat$ form an ep-system, and $X, {(p_n)}_{n \in \nat}$ is a projective limit of the projective system ${(p_{mn} \colon X'_n \to X'_m)}_{m \leq n \in \nat}$."*
  >
  > *"Corollary 5.4. The classes of coherent weakly Hausdorff spaces and of compact, coherent weakly Hausdorff spaces are not $\omega$-projective. Even $\omega$-projective limits of ep-systems of such spaces may fail to be weakly Hausdorff."*
- **Discrepancy**: The limit-cone identification is valid: because $\{c_k\} = \mathord{\uparrow}'_{k+1} c_k$ is Scott-open in $X'_{k+1}$, $(X, (p_n)_{n \in \mathbb{N}})$ is indeed a projective limit of $(p_{mn} \colon X'_n \to X'_m)_{m \le n}$ (`Papers.arxiv_2404_18614.isLimitKnijnenburgCohToElemCone`, `Papers.arxiv_2404_18614.knijnenburgCohLimitHomeomorph`). However, for $m < n$, $c_m \le'_m c_{m+1}$ holds in $X'_m$ whereas $c_m \not\le'_n c_{m+1}$ in $X'_n$. Consequently, the set-theoretic inclusion $e_{mn} \colon X'_m \hookrightarrow X'_n$ is neither monotone nor Scott-continuous, and $p_{01} \colon X'_1 \to X'_0$ admits no continuous section at all (so $(X'_n, p_{mn})$ is not an ep-system).
- **Lean counterexamples**: `Papers.arxiv_2404_18614.not_isEpProjection_knijnenburgCohStageProj` and `Papers.arxiv_2404_18614.not_isEpSystem_knijnenburgCohDiagram` (`Papers/arxiv_2404_18614/KnijnenburgCohExample.lean`), proving that $p_{01} \colon X'_1 \to X'_0$ is not a projection in any ep-pair and hence `knijnenburgCohDiagram` is not an ep-system.
- **Repaired statement**: The bonding maps $p_{mn} \colon X'_n \to X'_m$ ($m \le n$) form an $\omega$-projective system (`Papers.arxiv_2404_18614.knijnenburgCohDiagram`) of compact, coherent, Keimel–Lawson weakly Hausdorff spaces (`Papers.arxiv_2404_18614.compact_coherent_weaklyHausdorff_knijnenburgCohStage`) with projective limit homeomorphic to Knijnenburg's dcpo (`Papers.arxiv_2404_18614.knijnenburgCohLimitHomeomorph`), which fails to be Keimel–Lawson weakly Hausdorff (`Papers.arxiv_2404_18614.not_weaklyHausdorffSpace_knijnenburgCohLimit`). Furthermore, the ep-system assertion of Corollary 5.4 holds by imposing $c_i \le'' c_j$ for all $i \le j \in \mathbb{N}$ independently of the stage index $n$ (`Papers.arxiv_2404_18614.KnijnenburgCohEpStage` in `Papers/arxiv_2404_18614/KnijnenburgCohEpExample.lean`), yielding a genuine functorial ep-system (`Papers.arxiv_2404_18614.isEpSystem_knijnenburgCohEpDiagram`) of compact, coherent, Keimel–Lawson weakly Hausdorff spaces (`Papers.arxiv_2404_18614.compact_coherent_weaklyHausdorff_knijnenburgCohEpStage`) whose projective limit fails to be Keimel–Lawson weakly Hausdorff (`Papers.arxiv_2404_18614.not_weaklyHausdorffSpace_knijnenburgCohEpLimit`). Thus every conclusion of Corollary 5.4 holds: `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_coherentWeaklyHausdorffClass`, `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_compactCoherentWeaklyHausdorffClass`, `Papers.arxiv_2404_18614.exists_omegaSystem_not_weaklyHausdorff_of_compact_coherent`, and `Papers.arxiv_2404_18614.exists_epSystem_not_weaklyHausdorff_of_compact_coherent` (`Papers/arxiv_2404_18614/LocalStrongSobriety.lean`).
