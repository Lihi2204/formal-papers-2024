# On Fibered Burnside Rings, Fiber Change Maps and Cyclic Fiber Groups (`arXiv:2406.14513v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Benjamín García** and **Alberto G. Raggi-Cárdenas**, *On fibered Burnside rings, fiber change maps and cyclic fiber groups* (`arXiv:2406.14513v3`, `arXiv:2406.14513v3` [2025-03-04; `v1` 2025-03-01], `math.RT`).

## Formalization Notes

This document records a minor typographical discrepancy noted while formalizing **Benjamín García** and **Alberto G. Raggi-Cárdenas**, *On fibered Burnside rings, fiber change maps and cyclic fiber groups* (`arXiv:2406.14513v3`, `arXiv:2406.14513v3` [2025-03-04; `v1` 2025-03-01], `main.tex`). All main theorems, propositions, lemmas, corollaries, examples, and remarks in the paper are unaffected.

---

### 1. Species Basis Evaluation Formula (`main.tex:246`, `arXiv:2406.14513v3`)

### Source statement

In Section 3 (`main.tex`, lines 238–242), for a finite group $G$, an abelian group $A$ with finite $\mathrm{exp}(G)$-torsion, a characteristic-zero field $\mathbb{K}$ containing a root of unity of order $\mathrm{exp}(A_{\mathrm{exp}(G)})$, and a dual pair $(H, \Phi) \in \mathcal{D}_G^A$, the species $s^{G,A}_{H,\Phi} : B^A(G) \to \mathbb{K}$ is defined as the composite
$$B^A(G) \xrightarrow{\mathrm{res}^G_H} B^A(H) \xrightarrow{\pi_H} \mathbb{Z}\mathrm{Hom}(H, A) \xrightarrow{\Phi} \mathbb{K},$$
where $\pi_H([K, \phi]_H) = \phi$ if $K = H$ and $0$ otherwise. Immediately afterward (`main.tex`, lines 243–246), its evaluation on a standard basis element $[K, \phi]_G$ is printed as
$$s^{G,A}_{H,\Phi}([K, \phi]_G) = \sum_{\substack{gK \in G/K, \\ H \le {}^g K}} \Phi\left(({}^g\phi|_H)^{-1}\right).$$

### Discrepancy and consistent formulation

By the double-coset restriction formula (`main.tex`, line 222) and the definition of $\pi_H$, the composite $\Phi \circ \pi_H \circ \mathrm{res}^G_H$ evaluates on $[K, \phi]_G$ without the exponent $-1$:
$$s^{G,A}_{H,\Phi}([K, \phi]_G) = \sum_{\substack{gK \in G/K, \\ H \le {}^g K}} \Phi\left({}^g\phi|_H\right).$$
Indeed, every subsequent calculation in the paper uses $\Phi({}^g\phi|_H)$ without inversion:
- Theorem 3.2 (`main.tex`, line 266) and Remark 3.3 (`main.tex`, line 278) place the inverse $\Phi(\phi^{-1})$ on the dual orthogonal factor in $e^{G,A}_{H,\Phi}$ so that $s^{G,A}_{H,\Phi}(e^{G,A}_{H,\Phi}) = 1$;
- Section 3 (`main.tex`, line 283) identifies $\mathrm{ev}_h(\phi) = \phi(h)$ so that Corollary 3.5 (`main.tex`, lines 295–305) carries $\overline{\phi(h)}$;
- The proof of Proposition 4.7 (`main.tex`, line 416) explicitly writes $s^{G,C}_{H,\Phi}([L, f \circ \psi]_G) = \sum_{gL \in G/L,\, H \le {}^g L} \Phi({}^g(f \circ \psi)|_H)$ without an inverse.

When $\mathrm{exp}(A_{\mathrm{exp}(G)}) > 2$ (for instance $G = C_3$, $A = C_3$, $H = K = G$, and $\mathbb{K} = \mathbb{Q}(\zeta_3)$), $\Phi(\phi) = \zeta_3 \ne \zeta_3^{-1} = \Phi(\phi^{-1})$, so the literal inverted expression on line 246 differs from the composite definition $\Phi \circ \pi_H \circ \mathrm{res}^G_H$ on line 240.

### Formalized declarations

- **Counterexample and standing-hypothesis non-vacuity witness** (proved under standard Lean axioms in `Papers/arxiv_2406_14513/Section4Biset.lean`):
  - `Papers.arxiv_2406_14513.speciesRingHom_inv_formula_counterexample`
  - `Papers.arxiv_2406_14513.speciesRingHom_inv_formula_nonvacuous`
- **Consistent species basis and composite theorems** (`Papers/arxiv_2406_14513/Section3Species.lean` and `Papers/arxiv_2406_14513/Section4Biset.lean`):
  - `Papers.arxiv_2406_14513.speciesAlgHom_basis`
  - `Papers.arxiv_2406_14513.speciesAlgHom_eq_comp_trunc_res`
  - `Papers.arxiv_2406_14513.speciesRingHom_eq_lift_trunc_resAlgHom`

## Source & Attribution

- **Title**: *On fibered Burnside rings, fiber change maps and cyclic fiber groups*
- **Author(s)**: Benjamín García, Alberto G. Raggi-Cárdenas
- **Copyright**: Copyright © 2025 Benjamín García, Alberto G. Raggi-Cárdenas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.14513 (`arXiv:2406.14513v3`, latest revision `arXiv:2406.14513v3` [2025-03-04; `v1` submitted 2025-03-01], `arXiv math.RT`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: As provided in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is" without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv_2406_14513.lean` and `Papers/arxiv_2406_14513/*.lean`) and accompanying documentation (`README.md`) are an AI-generated Lean 4 formalization adapted from the arXiv preprint above, translating its mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, examples, and remarks into machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, examples, and remarks in `main.tex` (Sections 1–5) are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), including the external results recalled and used in the paper:

- **Boltje–Yılmaz Theorems 3.1 and 3.2** (species algebra isomorphism and primitive idempotent basis expansion for $B_{\mathbb{K}}^A(G)$),
- **Boltje's Ghost-Ring Integrality Criterion** (Proposition 5.2, congruence modulo $[N_G(H, \phi) : H]$ across all subcharacters),
- **Generalized Müller Restriction Fiber Lemma** (Lemma 5.3, restriction image, fiber cardinality, and character sums over $G / G^{[n]}$),
- **Hawkes–Isaacs–Özaydin Theorem 4.5** (Lemma 5.4, $[N_G(H) : H] \mid \mu(H, G)[G : H G']_0$).

One minor typographical discrepancy in a displayed intermediate formula (`main.tex`, line 246, where an extraneous inverse exponent appears in $\Phi(({}^g\phi|_H)^{-1})$ relative to the composite definition $s^{G,A}_{H,\Phi} = \Phi \circ \pi_H \circ \mathrm{res}^G_H$ on line 240 and the proof of Proposition 4.7 on line 416) is documented in [Formalization Notes](#formalization-notes) alongside a machine-checked counterexample under standard Lean axioms (`Papers.arxiv_2406_14513.speciesRingHom_inv_formula_counterexample` and `Papers.arxiv_2406_14513.speciesRingHom_inv_formula_nonvacuous`).

## Module & Theorem Map

### Reusable Library Foundations (`PaperLib/`)

- `PaperLib/GroupTheory/Abelianization/ExponentResidual.lean`: $n$-torsion subgroups `Subgroup.nTorsion`, $n$-exponent abelianization residuals `Subgroup.exponentResidual` ($G^{[n]} = [G, G] \vee \langle g^n \mid g \in G \rangle$), universal property, $n$-torsion homomorphism equivalences, and coprime residual index splitting.
- `PaperLib/GroupTheory/Abelianization/TorsionDuality.lean`: roots-of-unity bridges (`IsPrimitiveRoot.exists_iff_hasEnoughRootsOfUnity`), Pontryagin duality for $G / G^{[n]}$, and generalized Müller character restriction fiber sums.
- `PaperLib/GroupTheory/Subgroup/MobiusIndex.lean`: subgroup poset Möbius congruences (Dress's congruence mod $|G|$) and Hawkes–Isaacs–Özaydin Theorem 4.5 (`Subgroup.relIndex_normalizer_dvd_mu_mul_radical_index`).
- `PaperLib/RepresentationTheory/BurnsideRing/Fibered/Subcharacter.lean`: subcharacters $\mathcal{M}_G^A$, $G$-conjugation action, stabilizers $N_G(H, \phi)$, and orbit quotients $G \backslash \mathcal{M}_G^A$.
- `PaperLib/RepresentationTheory/BurnsideRing/Fibered/FiberedGSet.lean`: finite-orbit $A$-fibered $G$-sets, equivariant maps, disjoint unions, fiberwise tensor products, and free transitive orbit fibers $[H, \phi]_G$.
- `PaperLib/RepresentationTheory/BurnsideRing/Fibered/Defs.lean`: $A$-fibered Burnside $R$-algebra `FiberedBurnsideAlgebra R G A` ($B_R^A(G)$), integral ring `FiberedBurnsideRing G A` ($B^A(G)$), Mackey double-coset basis product, and Grothendieck ring morphism `FiberedGSet.toBurnside`.

### Paper Formalization (`Papers/arxiv_2406_14513/`)

| Source Section (`main.tex`) | Module | Principal Formalized Results |
|:--- |:--- |:--- |
| §1 (lines 131–174) | `Section1.lean` | $A_n$, `IsNTorsionGroup`, $G^{[n]}$ universal property (`exponentResidual_universal`), Lemma 1.1 (`lemma1`), Lemma 1.2 (`lemma2_iso1`–`lemma2_iso3`, `lemma2_comp`), Lemma 1.3 (`lemma3_part1`–`lemma3_part3`, `lemma3_part2_naturality`) |
| §2 (lines 176–194) | `Section2Ghost.lean` | Ghost ring `GhostRing R G A`, mark coordinates `orbitMark`, $G$-invariance (`isGhostInvariant_orbitMark`), and ghost basis `ghostBasis` |
| §2 (lines 180–194) | `Section2Ring.lean` | Commutative ring & $R$-algebra structure on $B_R^A(G)$, mark algebra homomorphism `markAlgHom`, torsion-free injectivity `markAlgHom_injective` |
| §2 (lines 185–194) | `Section2Iso.lean` | $|G| \cdot \mathrm{Coker}(\rho) = 0$ (`card_group_smul_mem_range_markAlgHom`), characteristic-zero isomorphism `markAlgEquiv` |
| §2, Example 2.1 (lines 189–191) | `Section2Example.lean` | Finite $G$-line bundles `GLineBundle`, monomial representation ring `MonomialRepRing K G`, ring isomorphism `monomialRepRingEquiv` ($D^{\mathbb{K}}(G) \simeq+* B^{\mathbb{K}^\times}(G)$) |
| §2 (lines 196–215) | `Section2Biset.lean` | Goursat subgroups $p_1, p_2, k_1, k_2$, twisted star product, biset tensor product $U \otimes_G X$, transitive biset map `transitiveBisetAlgMap` (Eq. 1), composition functoriality |
| §2 (lines 216–226) | `Section2Ops.lean` | Induction `indAlgMap` ($\mathrm{ind}_H^G$), restriction `resAlgHom` ($\mathrm{res}_H^G$), Frobenius reciprocity |
| §2 (lines 216–226) | `Section2InflDef.lean` | Inflation `infAlgHom`, deflation `defAlgMap`, isomorphism transport `isoAlgEquiv`, conjugation `conjAlgEquiv` |
| §3 (lines 236–281) | `Section3Species.lean` | Dual subcharacters `DualSubcharacter`, truncation `truncHomMap`, species `speciesAlgHom` / `speciesRingHom`, Boltje–Yılmaz Theorem 3.1 (`boltjeYilmaz_speciesAlgEquiv`) & Theorem 3.2 (`primitiveIdempotent_eq_sum_perp`), Remark 3.3 (`primitiveIdempotent_eq_sum`) |
| §2 (line 194) & §3 (lines 283–306) | `Section3Cyclic.lean` | Splitting fields `IsSplittingField`, cyclic dual pairs `CyclicDualPair` ($\mathcal{D}_G^{C_n}$), Corollary 3.4 (`cyclicSpeciesRingHom_bijective`), Corollary 3.5 (`cyclicPrimitiveIdempotent_eq_sum`, `cyclicPrimitiveIdempotent_eq_sum_perp`, Eqs. 4–5) |
| §3 (lines 310–324) | `Section3IndRes.lean` | Lemma 3.6 (`resAlgHom_cyclicPrimitiveIdempotent`, `indAlgMap_resAlgHom_cyclicPrimitiveIdempotent`, `indAlgMap_cyclicPrimitiveIdempotent`) |
| §4 (lines 334–367, 403–422) | `Section4Maps.lean` | Definition 4.1 & Proposition 4.2 (`fiberChangeAlgHom`, `fiberChangeRingHom`), Proposition 4.3 (`fiberChangeRingHom_injective_iff`), Proposition 4.4 (`fiberChangeRingHom_bijective_iff_of_injective`), Proposition 4.7 (`speciesAlgHom_comp_fiberChangeAlgHom`, `fiberChangeAlgHom_primitiveIdempotent`) |
| §4 (lines 369–400, 424–450) | `Section4Biset.lean` | Equations 6–7 (`fiberChange_transitiveBisetAlgMap_of_ker_le`), Theorem 4.5 (`fiberChange_commutes_transitiveBiset_iff`), Theorem 4.6 (`fiberChange_commutes_rightFree_transitiveBiset`), cyclic maps $(i_{t,n})_*$ & $(\pi_{n,t})_*$ (with $C_{p^2} \times C_p$ non-surjectivity `cyclicProjAlgHom_not_surjective_p2_p`), Corollary 4.8 (`cyclicIncl_primitiveIdempotent`, `cyclicProj_primitiveIdempotent`, `cyclicProj_one_primitiveIdempotent`), and `main.tex:246` formalization note |
| §5 (lines 455, 472–480) | `Section5Criterion.lean` | Integral Burnside subring `integralBurnsideSubring`, general conductor `conductor` ($c^{G,A}_{H,\Phi}$), Proposition 5.2 (`boltje_integrality_iff`) |
| §5 (lines 484–544) | `Section5Prelude.lean` | Lemma 5.3 (`mullerLemma_part1`–`mullerLemma_part3`), Lemma 5.4 (`hawkesIsaacsOzaydin_thm45`), auxiliary elements $x_\lambda$ & $y_g$ (Eqs. 10–14) |
| §5 (lines 457, 546–599) | `Section5Conductors.lean` | Cyclic conductor `cyclicConductor` ($c^{G,n}_{H,h}$), Proposition 5.5 (`index_mul_radical_smul_cyclicPrimitiveIdempotent_mem`, `cyclicConductor_dvd_index_mul_radical`), Proposition 5.6 (`index_mul_radical_dvd_cyclicConductor`) |
| §5 (lines 455–470, 599–607) | `Section5Main.lean` | $\mathbb{Q}[\zeta]$-rationality (`primitiveIdempotent_coeff_mem_adjoin`), base-field invariance (`conductor_fieldExtension`, `cyclicConductor_eq_of_hasEnoughRootsOfUnity`), **Main Theorem 5.1** (`cyclicConductor_eq`), extreme cases $n = 1$ (`cyclicConductor_one`) & $n = \mathrm{exp}(G)$ (`cyclicConductor_exponent`), Example 5.7 (`monomialRepRingEquivCyclic`, `monomialRepRingEquivNTorsionUnits`, `cyclicConductor_of_not_dvd_index_commutator`, `cyclicConductor_of_index_commutator_eq_prime_pow_mul`) |
| §5, Remark 5.8 (lines 609–615) | `Section5Remark.lean` | Conductor ratio `cyclicConductorRatio` ($r^{G,n}_{H,h}$), top-group minimum characterization `cyclicConductorRatio_top_eq_sInf`, refined upper bound `cyclicConductorRatioUpperBound` ($u^{G,n}_{H,h}$), and coprime equality `cyclicConductorRatioUpperBound_eq_radical_of_coprime` |
