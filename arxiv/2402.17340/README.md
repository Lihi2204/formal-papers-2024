# Formalization of `arXiv:2402.17340v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hiroyuki Ochiai, *A D-module approach to invariant distributions with finitely many orbits* (`arXiv:2402.17340v2`, 2024-02-27), compiled from `main.tex`.

## Source & Attribution

- **Title**: *A D-module approach to invariant distributions with finitely many orbits*
- **Author(s)**: Hiroyuki Ochiai
- **Copyright**: Copyright © 2024 Hiroyuki Ochiai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.17340 (`arXiv:2402.17340`, specifically `arXiv:2402.17340v2`); arXiv math.RT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in this formalization are proved inside `namespace Papers.arxiv_2402_17340` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

- **Complete §2 ($n = 2$) and §3 ($n = 3$) coverage**: Every formalizable definition, construction, lemma, proposition, theorem, corollary, and remark in compiled `main.tex` (§2.1–§2.5 and §3.1) is formalized on canonical shared carriers (`Matrix`, `LieSubalgebra`, `UniversalEnvelopingAlgebra`, `MulAction.orbit`, `IsManifold` / `ChartedSpace`, `WeylAlgebra`, `WeylAlgebra.IsHolonomic`, `Submodule.IsRealForm`, `LieSubalgebra.IsLieRealForm`, and Schwartz `Distribution` / `TestFunction`).
- **Abstract $\mathcal{D}$-module and Schwartz distribution realizations**: The solution-space inclusion theorems (`diagram_solutionSpaces_n2`, `diagram_solutionSpaces_n3`) and $\mathrm{Hom}_{\mathcal{D}}(\mathcal{M}_{1l}, F) \simeq \mathrm{Sol}(\mathcal{I}_{1l}, F)$ (`homQuotientEquivSolSpace_M1N2`, `homQuotientEquivSolSpace_M1N3`) are proved for arbitrary left $\mathcal{D}$-modules $F$ (subsuming $\mathcal{B}_{X_\mathbb{R}}$) and instantiated concretely on the complex-valued Schwartz distribution spaces $\mathcal{D}'(X_\mathbb{R})$ (`diagram_solutionSpaces_n2_dist`, `diagram_solutionSpaces_n3_dist`), where Tauchi's distributions $T_2^l$ and $T_0^l$ live natively (multidimensional Sato hyperfunctions $\mathcal{B}_{X_\mathbb{R}}$ and the embedding $\mathcal{D}'(X_\mathbb{R}) \hookrightarrow \mathcal{B}_{X_\mathbb{R}}$ are not yet formalized in `Mathlib` or `TauCeti`).
- **Section 3.1 character discrepancy & repair**: The printed Section 3.1 formulas in `main.tex` (lines 751, 758, 774, 780, 790–801) assign $\chi_l(E_{66}) = 0$, which prevents $(\rho - \chi_l)(\mathfrak{h}_1) \subseteq \mathcal{I}_{1l}$, $\mathcal{I}_3 \subseteq \mathcal{I}_{1l}$, and $\mathfrak{h}_{3\mathbb{R}}$-invariance of $T_0^l$. This formalization proves four explicit disproofs of the printed statements under standard Lean axioms and proves all downstream Section 3.1 claims under the sharp repair $\chi_l(E_{66}) = 1$ ($\chi = 0$ on $\mathfrak{h}_3$). See [Formalization Notes](#formalization-notes).
- **Auxiliary §3.1 remarks**: For $l = 0$ in the proof of Lemma 10 (`main.tex` lines 677–691), $z_3^0 = 1 \in \mathcal{I}'_0$ gives $\mathcal{M}'_0 = 0$ (`instSubsingletonModuleMPrimeN3Zero`), while $\mathcal{M}'_l$ is simple and holonomic for every $l \ge 1$ (`instIsSimpleModuleMPrimeN3Succ`, `isHolonomic_moduleMPrimeN3`); thus $\mathcal{D}/\mathcal{I}''_0 \simeq \mathcal{M}'_1$ and the direct-sum isomorphism and simplicity argument remain valid for all $l \in \mathbb{N}$ (with $P = P_1 \partial_4 + P_2 \partial_5$ in line 715 where the preprint prints a duplicate $\partial/\partial z_4$).

## Module Map

Root export module: [`Papers/arxiv_2402_17340.lean`](Papers/arxiv_2402_17340/).

Reusable paper-independent real-form infrastructure (`Submodule.IsRealForm`, `LieSubalgebra.IsLieRealForm`, `Submodule.matrixVecRealForm`, `LieSubalgebra.matrixLieRealForm`) lives in [`PaperLib/Algebra/Lie/RealForm.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Lie/RealForm.lean).

### Section 2 ($n = 2$)

| Module | `main.tex` Lines / Statements | Key Declarations (`Papers.arxiv_2402_17340.*`) |
| :--- | :--- | :--- |
| [`LieAlgebra.lean`](Papers/arxiv_2402_17340/LieAlgebra.lean) | §2.1 L112–218, §2.2 L313–316 | `E4`, `cartanA`, `nilpN`, `h1`, `h2`, `h3`, `h1_toSubmodule_eq_sup_disjoint`, `permC`, `iota`, `mem_map_iota_h{1,2,3}_iff`, `instIsSolvableH{1,2,3}`, `finrank_h{1,2,3}` |
| [`RealForm.lean`](Papers/arxiv_2402_17340/RealForm.lean) | §2.2 L222–319 (Lemma 1) | `involutionJ`, `XReal`, `isRealForm_XReal`, `finrank_XReal`, `gReal`, `h{1,2,3}Real`, `h1Real_eq_h2Real`, `isLieRealForm_h{2,3}Real`, `not_isLieRealForm_h1Real`, `mem_map_iota_{g,h2,h3}Real_iff`, `finrank_h{1,2,3}Real` |
| [`ComplexOrbits.lean`](Papers/arxiv_2402_17340/ComplexOrbits.lean) | §2.3.1 L329–368 (Lemma 2), §2.3.2 Remark 4 L397–402 | `permCGL`, `iotaGrp`, `H{1,2,3}Grp`, `iotaH{1,2,3}Grp`, `O`, `O'`, `Oij`, `O12c`, `O21c`, `orbit_iotaH2Grp_eq_Oij`, `orbit_iotaH3Grp_eq_{Oij,O12c,O21c}`, `orbit_iotaH1Grp_eq`, `infinite_orbits_{iotaH3Grp,H3Grp}` |
| [`RealOrbits.lean`](Papers/arxiv_2402_17340/RealOrbits.lean) | §2.3.2 L373–402 (Lemma 3, Remark 4), §2.5 L606 | `GRealGrp`, `H{1,2,3}RealGrp`, `O{22,11,00}Real`, `closure_O11Real_eq`, `orbit_{H3RealGrp,H2RealGrp}_eq`, `V1Subspace`, `V{1,0}RealSubspace`, `O{22,11,00}ComplexOpens`, `O{22,11,00}RealOpens`, `isManifold_O{22,11,00}{Complex,Real}Opens`, `contMDiff_inclO{22,11,00}Real`, `realForm_orbits_sec232`, `finite_orbits_H3RealGrp`, `ncard_orbits_H3RealGrp` |
| [`DModuleN2.lean`](Papers/arxiv_2402_17340/DModuleN2.lean) | §2.4 L406–515 (Lemma 5, eq. (1)–(2), Theorem 6) | `idealJYXN2`, `moduleBYXN2`, `delta24`, `partialFourier24`, `instIsSimpleModuleBYXN2`, `isHolonomic_moduleBYXN2`, `bernsteinMultiplicity_moduleBYXN2`, `characteristicRadical_moduleBYXN2`, `sectionTlN2`, `idealI1N2`, `annihilator_sectionTlN2`, `idealI3N2`, `moduleM1N2`, `moduleM3N2`, `moduleM1N2EquivBYX`, `instIsSimpleModuleM1N2`, `isHolonomic_moduleM1N2`, `surjective_quotientMap_M3_to_M1`, `surjective_quotientMapM3ToDirectSum`, `not_isHolonomic_moduleM3N2` |
| [`LieDModuleN2.lean`](Papers/arxiv_2402_17340/LieDModuleN2.lean) | §2.4 L517–571 (eq. (3)–(4), Remark 7) | `operators_mem_idealI3N2`, `vecFieldLieHom`, `rhoSubChi`, `charChiLN2`, `charChiN2`, `charChiLN2_comp_inclusion`, `diagram_inclusions_n2`, `envelopingRho4`, `eulerOp4`, `range_envelopingRho4`, `kernelWitnessU4`, `envelopingRho4_kernelWitnessU4`, `kernelWitnessU4_ne_zero`, `not_injective_envelopingRho4` |
| [`WirtingerDModule.lean`](Papers/arxiv_2402_17340/WirtingerDModule.lean) | §2.5 L574–616, §3.1 L783–801 | `wirtinger{X,D}Op`, `isWeylPair_wirtinger`, `wirtingerAlgHom`, `transportDistEquiv`, `transportDistEquiv_wirtingerAlgHom`, `dsupport_wirtingerAlgHom_subset`, `splitLastCLE`, `wirtingerDelta{Base,}`, `wirtingerDelta_ne_zero`, `dsupport_wirtingerDelta_subset`, `solSpace`, `homQuotientEquivSolSpace`, `iSupIndep_solSpace_of_eigen` |
| [`InvariantDistributionsN2.lean`](Papers/arxiv_2402_17340/InvariantDistributionsN2.lean) | §2.5 L574–616 (Theorem 8, eq. (5), Proposition 9) | `sol{H3,I3,H1,I1}N2`, `iSupIndep_sol{H1,I1}N2`, `diagram_solutionSpaces_n2`, `homQuotientEquivSolSpace_M1N2`, `xRealEquiv`, `deltaZ2ConjDist`, `byxN2ToDist`, `injective_byxN2ToDist`, `tauchiT2`, `tauchiT2_eq_{pow_mul,byxN2ToDist}`, `tauchiT2_ne_zero`, `linearIndependent_tauchiT2`, `tauchiT2_relInvariant_h{1,3}Real`, `dsupport_tauchiT2_eq`, `diagram_solutionSpaces_n2_dist` |

### Section 3 ($n = 3$)

| Module | `main.tex` Lines / Statements | Key Declarations (`Papers.arxiv_2402_17340.*`) |
| :--- | :--- | :--- |
| [`DModuleN3BYX.lean`](Papers/arxiv_2402_17340/DModuleN3BYX.lean) | §3.1 L623–634, L677–692 | `partialFourier36`, `idealJYXN3`, `moduleBYXN3`, `delta36`, `instIsSimpleModuleBYXN3`, `isHolonomic_moduleBYXN3`, `idealIPrimeN3`, `moduleMPrimeN3`, `idealIPrimeN3_zero_eq_top`, `instSubsingletonModuleMPrimeN3Zero`, `instIsSimpleModuleMPrimeN3Succ`, `isHolonomic_moduleMPrimeN3`, `X1_notMem_idealIPrimeN3_succ` |
| [`DModuleN3.lean`](Papers/arxiv_2402_17340/DModuleN3.lean) | §3.1 L635–739 (eq. (6)–(9), Lemma 10) | `sectionTlN3`, `sectionTlN3_{succ_eq_sum_deriv,eq_det_factor,ne_zero}`, `idealI1N3`, `moduleM1N3`, `idealIDoublePrimeN3`, `quotientIDoublePrimeEquiv`, `one_notMem_idealI1N3`, `instIsSimpleModuleM1N3`, `annihilator_sectionTlN3`, `moduleM1N3EquivBYX`, `isHolonomic_moduleM1N3` |
| [`LieDModuleN3.lean`](Papers/arxiv_2402_17340/LieDModuleN3.lean) | §3.1 L740–782 (with character disproofs & repair) | `E6`, `h1N3`, `h3N3`, `finrank_h{1,3}N3`, `instIsSolvableH{1,3}N3`, `charChiLN3Printed`, `charChiN3Printed`, `idealI3N3Printed`, `not_range_rhoSubChi_charChiLN3Printed_subset_idealI1N3`, `not_idealI3N3Printed_le_idealI1N3`, `not_range_rhoSubChi_charChiN3Printed_subset_idealI1N3`, `charChiLN3`, `charChiN3`, `idealI3N3`, `moduleM3N3`, `diagram_inclusions_n3`, `surjective_quotientMap_M3_to_M1_n3`, `surjective_quotientMapM3ToDirectSumN3`, `not_isHolonomic_moduleM3N3` |
| [`InvariantDistributionsN3.lean`](Papers/arxiv_2402_17340/InvariantDistributionsN3.lean) | §3.1 L781–803 (Lemma 11, $\mathfrak{h}_{3\mathbb{R}}$ L792–801) | `involutionJ6`, `XReal6`, `gReal6`, `h3N3Real`, `isLieRealForm_h3N3Real`, `finrank_h3N3Real`, `mem_h3N3Real_iff`, `sol{H3,I3,H1,I1}N3`, `diagram_solutionSpaces_n3`, `homQuotientEquivSolSpace_M1N3`, `xReal6Equiv`, `deltaZ3ConjDist`, `byxN3ToDist`, `injective_byxN3ToDist`, `tauchiT0`, `tauchiT0_mem_solI1N3`, `tauchiT0_relInvariant_h3N3Real`, `tauchiT0_ne_zero`, `linearIndependent_tauchiT0`, `dsupport_tauchiT0_subset`, `not_tauchiT0_relInvariant_charChiN3Printed`, `diagram_solutionSpaces_n3_dist` |

## Formalization Notes

All file references and line numbers below refer to `main.tex` (`arXiv:2402.17340v2`, 2024-02-27).

### 1. Statement Discrepancy: Character $\chi_l(E_{66})$, Restricted Character $\chi$, and $\mathcal{I}_3$ for $n = 3$

- **Source location**: `main.tex`, Section 3.1, lines 751, 758, 774, 780, and 790–801 (`arXiv:2402.17340v2`).
- **Printed statements**:
  1. Line 751 defines the character $\chi_l : \mathfrak{h}_1 \to \mathbb{C}$ by $\chi_l(E_{1j}) = \chi_l(E_{i6}) = \chi_l(E_{42} + E_{53}) = 0$ (where $2 \le i \le 6$ from line 742), setting $\chi_l(E_{66}) = 0$.
  2. Line 758 claims $(\rho - \chi_l)(\mathfrak{h}_1) \subset \mathcal{I}_{1l}$.
  3. Restricting to $\mathfrak{h}_3$ yields $\chi(E_{44} + E_{55} + E_{66}) = -1 + 0 = -1$, so line 774 defines $\mathcal{I}_3$ using the generator $z_4 \partial_4 + z_5 \partial_5 + z_6 \partial_6 - 1$, and line 780 claims $(\rho - \chi)(\mathfrak{h}_3) \subset \mathcal{I}_3 \subset \mathcal{I}_{1l}$.
  4. Lines 790–801 state that Tauchi's distribution $T_0^l$ is relatively invariant under $\mathfrak{h}_{3\mathbb{R}}$ with this character $\chi$.
- **Reason for discrepancy**: Under the standing definitions of Lemma 10 (line 658) and $\rho(E_{ij}) = -z_j \partial_i$ (line 756), we have $z_6 \in \mathcal{I}_{1l}$ and $\partial_6 z_6 - z_6 \partial_6 = 1$, so
  $$-z_6 \partial_6 = 1 - \partial_6 z_6 \equiv 1 \pmod{\mathcal{I}_{1l}}.$$
  Consequently, setting $\chi_l(E_{66}) = 0$ gives $(\rho - \chi_l)(E_{66}) = -z_6 \partial_6 \equiv 1 \pmod{\mathcal{I}_{1l}}$, and the printed generator $z_4 \partial_4 + z_5 \partial_5 + z_6 \partial_6 - 1 = (z_4 \partial_4 + z_5 \partial_5 - 1) + \partial_6 z_6 - 1$ satisfies the same congruence modulo $\mathcal{I}_{1l}$ (whereas $1 \notin \mathcal{I}_{1l}$). Moreover, for the identity matrix $I_6 = (E_{11} + E_{22} + E_{33}) + (E_{44} + E_{55} + E_{66}) \in \mathfrak{h}_{3\mathbb{R}}$ ($a = 1$, $b = c = 0$), the printed character has $\chi^{\mathrm{print}}(I_6) = -1$, so $(\rho - \chi^{\mathrm{print}})(I_6) T_0^l = T_0^l \neq 0$.
- **Formal disproofs and non-vacuity witnesses (standard Lean axioms)**:
  - `Papers.arxiv_2402_17340.not_range_rhoSubChi_charChiLN3Printed_subset_idealI1N3` ([`LieDModuleN3.lean`](Papers/arxiv_2402_17340/LieDModuleN3.lean)): proves $\mathrm{range}((\rho - \chi_l^{\mathrm{print}})_{\mid \mathfrak{h}_1}) \nsubseteq \mathcal{I}_{1l}$ for every $l \in \mathbb{N}$.
  - `Papers.arxiv_2402_17340.not_idealI3N3Printed_le_idealI1N3` ([`LieDModuleN3.lean`](Papers/arxiv_2402_17340/LieDModuleN3.lean)): proves $\mathcal{I}_3^{\mathrm{print}} \nleq \mathcal{I}_{1l}$ for every $l \in \mathbb{N}$.
  - `Papers.arxiv_2402_17340.not_range_rhoSubChi_charChiN3Printed_subset_idealI1N3` ([`LieDModuleN3.lean`](Papers/arxiv_2402_17340/LieDModuleN3.lean)): proves $\mathrm{range}((\rho - \chi^{\mathrm{print}})_{\mid \mathfrak{h}_3}) \nsubseteq \mathcal{I}_{1l}$ for every $l \in \mathbb{N}$.
  - `Papers.arxiv_2402_17340.not_tauchiT0_relInvariant_charChiN3Printed` ([`InvariantDistributionsN3.lean`](Papers/arxiv_2402_17340/InvariantDistributionsN3.lean)): proves that $T_0^l$ is not relatively invariant under $\mathfrak{h}_{3\mathbb{R}}$ with character $\chi^{\mathrm{print}}$ for any $l \in \mathbb{N}$.
  - Standing-hypothesis non-vacuity witnesses: `Papers.arxiv_2402_17340.one_notMem_idealI1N3` ([`DModuleN3.lean`](Papers/arxiv_2402_17340/DModuleN3.lean)), proving $1 \notin \mathcal{I}_{1l}$ (so $\mathcal{M}_{1l} \neq 0$) for every $l \in \mathbb{N}$; and `Papers.arxiv_2402_17340.one_mem_h3N3Real` and `Papers.arxiv_2402_17340.tauchiT0_ne_zero` ([`InvariantDistributionsN3.lean`](Papers/arxiv_2402_17340/InvariantDistributionsN3.lean)), proving $I_6 \in \mathfrak{h}_{3\mathbb{R}}$ and $T_0^l \neq 0$ in $\mathcal{D}'(X_\mathbb{R})$ for every $l \in \mathbb{N}$.
- **Sharp repair**: Replace $\chi_l(E_{66}) = 0$ by $\chi_l(E_{66}) = 1$ (while keeping $\chi_l(E_{i6}) = 0$ for $2 \le i \le 5$), matching $\chi_l(E_{44}) = 1$ in the $n = 2$ case (`main.tex` line 537). Then $(\rho - \chi_l)(E_{66}) = -\partial_6 z_6 \in \mathcal{I}_{1l}$, the restricted character on $\mathfrak{h}_3$ is $\chi = 0$ (`charChiN3`), and the second generator of $\mathcal{I}_3$ (`idealI3N3`) is $z_4 \partial_4 + z_5 \partial_5 + z_6 \partial_6$. With this repair, all downstream Section 3.1 results hold verbatim under standard Lean axioms (`diagram_inclusions_n3`, `surjective_quotientMapM3ToDirectSumN3`, `not_isHolonomic_moduleM3N3`, `diagram_solutionSpaces_n3`, `tauchiT0_relInvariant_h3N3Real`, and `diagram_solutionSpaces_n3_dist`).
