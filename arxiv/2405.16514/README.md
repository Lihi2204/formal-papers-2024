# Formalization of arXiv:2405.16514 — *The stable category of monomorphisms between (Gorenstein) projective modules with applications*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Abdolnaser Bahlekeh, Fahimeh Sadat Fotouhi, Mohammad Amin Hamlehdari, and Shokrollah Salarian, *The stable category of monomorphisms between (Gorenstein) projective modules with applications* ([arXiv:2405.16514](https://arxiv.org/abs/2405.16514))
- **Source**: `main.tex`
- **Root umbrella**: `Papers/arxiv-2405.16514.lean` (`Papers.arxiv_2405_16514`)
- **`PaperLib` prerequisites authored**:
  - `PaperLib.RingTheory.Gorenstein.SingularityTriangulated` (`PaperLib/RingTheory/Gorenstein`)
  - `PaperLib.RingTheory.Gorenstein.SingularityRegularity` (`PaperLib/RingTheory/Gorenstein`)
- **Reused foundations**:
  - `PaperLib.RingTheory.Gorenstein.IwanagaGorenstein`, `PaperLib.CommutativeAlgebra.MatrixFactorization.Singularity.Orlov`, `PaperLib.RingTheory.BigCohenMacaulay.SystemOfParameters`
  - `TauCeti.CategoryTheory.Exact.*`, `TauCeti.Algebra.Homology.GorensteinProjective.*`, `TauCeti.CommutativeAlgebra.MatrixFactorization.*`, `TauCeti.Algebra.Homology.DerivedCategory.*`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s.

## Formalization Notes

No mathematical divergences or missing hypotheses are introduced relative to `main.tex`. Several results in Section 2 (`Basic.lean`, `Frobenius.lean`) and Section 3 (`MatrixFactorization.lean`, `CokernelEquivalence.lean`, `Singularity.lean`) hold over any commutative Noetherian ring $S$ and nonzerodivisor $\omega \in S$ rather than requiring $S$ to be local with $\omega \in \mathfrak{n}$; the local and $\omega \in \mathfrak{n}$ hypotheses are restored for the Iwanaga–Gorenstein and regularity characterizations in Theorem 1.2 and Theorems 3.5–3.6. In Remark 2.5 and Proposition 2.7, "epimorphism in $\mathrm{Mon}(\omega, \mathcal{G})$" is formalized as an ambient epimorphism in $\mathsf{Mor}(S)$ (componentwise surjective, i.e., a deflation of the exact structure), matching the paper's diagram and proof.

## Source & Attribution

- **Title**: *The stable category of monomorphisms between (Gorenstein) projective modules with applications*
- **Author(s)**: Abdolnaser Bahlekeh, Fahimeh Sadat Fotouhi, Mohammad Amin Hamlehdari, Shokrollah Salarian
- **Copyright**: Copyright © 2024 Abdolnaser Bahlekeh, Fahimeh Sadat Fotouhi, Mohammad Amin Hamlehdari, Shokrollah Salarian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16514 (`arXiv:2405.16514v2`); DOI: https://doi.org/10.1515/forum-2023-0317
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **Monomorphism Categories and Quillen Exact Structures (`Basic.lean`)**:
   - Models $\mathrm{Mon}(\omega, \mathcal{G})$ (`MonGorensteinProjectiveCat S ω`) and $\mathrm{Mon}(\omega, \mathcal{P})$ (`MonProjectiveCat S ω`) directly as full subcategories of the abelian arrow category `Arrow (FGModuleCat S)` of finitely generated $S$-modules, with canonical `ExactStructure` from `TauCeti`.
   - Proves Example 2.3: $\mathrm{Mon}(2, \mathcal{G})$ over $\mathbb{Z}_{(2)}$ is **not** extension-closed in $\mathsf{Mor}(\mathbb{Z}_{(2)})$ (`not_isExtensionClosed_isMonGorensteinProjective_intLocTwo`).
   - Verifies Quillen's exact category axioms directly (Lemma 2.4, Remark 2.5, Propositions 2.6, 2.7, 2.8), and proves Corollary 2.9: $\mathrm{Mon}(\omega, \mathcal{P})$ is an extension-closed exact subcategory of $\mathrm{Mon}(\omega, \mathcal{G})$.
2. **Frobenius Structures, Null-Homotopy, and Stable Inclusion (`Frobenius.lean`)**:
   - Formalizes Lemmas 2.10, 2.11, 2.12, 2.13 (the unique natural companion morphism $g_\Sigma$ satisfying $g \circ g_\Sigma = \omega \cdot \mathrm{id}_P$ and $g_\Sigma \circ g = \omega \cdot \mathrm{id}_G$), Proposition 2.14 (enough projectives and injectives), Lemma 2.15 (projective-injective characterization as retracts of $(Q \xrightarrow{\mathrm{id}} Q) \oplus (P \xrightarrow{\omega} P)$), Theorem 2.16 ($\mathrm{Mon}(\omega, \mathcal{G})$ is Frobenius), Corollary 2.17 ($\mathrm{Mon}(\omega, \mathcal{P})$ is a Frobenius subcategory with the same projective objects), Remark 2.18 (null-homotopy coincides with factoring through projectives), and Theorem 1.1(1) / Theorem 2.19 (the fully faithful triangle functor $\underline{i} : \underline{\mathrm{Mon}}(\omega, \mathcal{P}) \hookrightarrow \underline{\mathrm{Mon}}(\omega, \mathcal{G})$).
3. **Equivalence with Matrix Factorizations and $\mathsf{DB}(\omega)$ (`MatrixFactorization.lean`)**:
   - Identifies $\mathsf{Pair}(\omega)$ and $\mathsf{DB}(\omega)$ with `TauCeti.MatrixFactorization S ω` and `TauCeti.MatrixFactorization.HomotopyCategory (S := S) (w := ω)` (Section 3, 3.1).
   - Constructs the exact additive equivalence $\mathrm{Mon}(\omega, \mathcal{P}) \simeq \mathsf{Pair}(\omega)$ (`monProjectiveEquivMatrixFactorization`), proves Theorem 3.2 (`stableMonProjectiveEquivPair`, `stableMonProjectiveEquivPair_isTriangulated`), Corollary 3.3 / Theorem 1.1(2) (`stableMonProjectiveEquivDB`, `stableMonProjectiveEquivDB_isTriangulated`), and gives a concrete non-vacuity witness on $(\mathbb{Z}_{(2)}, 4)$.
4. **Cokernel Triangle Equivalence (`CokernelEquivalence.lean`)**:
   - Proves Proposition 3.4 over any commutative Noetherian ring $S$ and nonzerodivisor $\omega \in S$: for $(G \xrightarrow{f} P) \in \mathrm{Mon}(\omega, \mathcal{G})$, $\mathrm{Coker}(f)$ is finitely generated Gorenstein-projective over $R = S/(\omega)$ (`isGorensteinProjective_cokernelMod`), and the induced stable cokernel functor $\underline{T}_1 : \underline{\mathrm{Mon}}(\omega, \mathcal{G}) \xrightarrow{\sim} \underline{\mathcal{G}}(R)$ is a triangle equivalence (`stableMonGorensteinProjectiveEquivGorensteinProjective`, `stableMonGorensteinProjectiveEquivGorensteinProjective_isTriangulated`), with all three equivalence properties (fullness, faithfulness, essential surjectivity) proved unconditionally under standard Lean axioms.
5. **Singularity Category Functors, Gorensteinness, and Regularity (`Singularity.lean`)**:
   - Formalizes Theorem 3.5 / Theorem 1.2(1): $T : \underline{\mathrm{Mon}}(\omega, \mathcal{G}) \to \mathsf{D}_{\mathrm{sg}}(R)$ is a fully faithful triangle functor (`monGorensteinProjectiveToSingularity_full`, `_faithful`, `_isTriangulated`), and for a commutative Noetherian local ring $(S, \mathfrak{n})$ with $\omega \in \mathfrak{n}$ a nonzerodivisor, $T$ is essentially surjective iff $R = S/(\omega)$ is Gorenstein iff $S$ is Gorenstein (`essSurj_monGorensteinProjectiveToSingularity_iff`).
   - Formalizes Theorem 3.6 / Theorem 1.2(2): $T \circ \underline{i} : \underline{\mathrm{Mon}}(\omega, \mathcal{P}) \to \mathsf{D}_{\mathrm{sg}}(R)$ is a fully faithful triangle functor, and is essentially surjective iff $S$ is a regular local ring (`essSurj_monProjectiveToSingularity_iff_isRegularLocalRing`).
   - Establishes the commutative comparison diagram of Section 1 (`stableMonProjectiveEquivDBCompToSingularityIso`) and a joint non-degenerate intended-domain witness on $S = \mathbb{Z}_{(2)}$, $\omega = 4$ (where $R \cong \mathbb{Z}/4\mathbb{Z}$ is a singular Gorenstein hypersurface with nontrivial singularity category).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Thm. 1.1(1) & Sec. 2, Thm. 2.19 (lines 240, 409–412) | `Frobenius.lean` | `stableMonProjectiveInclusion`, `_full`, `_faithful`, `_isTriangulated` |
| Sec. 1, Thm. 1.1(2) & Sec. 3, 3.1, Thm. 3.2, Cor. 3.3 (lines 240, 421–446) | `MatrixFactorization.lean` | `monProjectiveEquivMatrixFactorization`, `stableMonProjectiveEquivPair`, `stableMonProjectiveEquivPair_isTriangulated`, `stableMonProjectiveEquivDB`, `stableMonProjectiveEquivDB_isTriangulated` |
| Sec. 1, Thm. 1.2(1) & Sec. 3, Thm. 3.5 (lines 247, 459–464) | `Singularity.lean` | `monGorensteinProjectiveToSingularity`, `_full`, `_faithful`, `_isTriangulated`, `essSurj_monGorensteinProjectiveToSingularity_iff` |
| Sec. 1, Thm. 1.2(2) & Sec. 3, Thm. 3.6 (lines 247, 466–469) | `Singularity.lean` | `monProjectiveToSingularity`, `_full`, `_faithful`, `_isTriangulated`, `essSurj_monProjectiveToSingularity_iff_isRegularLocalRing` |
| Sec. 1, Commutative Diagram (line 256) | `Singularity.lean` | `stableMonProjectiveEquivDBCompToSingularityIso` |
| Sec. 2, Defs. 2.1–2.2, Ex. 2.3, Lem. 2.4, Rem. 2.5, Props. 2.6–2.8, Cor. 2.9 (lines 269–340) | `Basic.lean` | `MonGorensteinProjectiveCat`, `MonProjectiveCat`, `not_isExtensionClosed_isMonGorensteinProjective_intLocTwo`, `isMonGorensteinProjective_cokernel_comp`, `isMonGorensteinProjective_X₁_of_shortExact`, `exists_isPushout_of_isInflation`, `exists_isPullback_of_isDeflation`, `exactStructure`, `projectiveExactStructure` |
| Sec. 2, Lems. 2.10–2.13, Prop. 2.14, Lem. 2.15, Thm. 2.16, Cor. 2.17, Rem. 2.18 (lines 344–406) | `Frobenius.lean` | `exists_factor_shortExact_hom`, `nonempty_splitting_cobaseChange_smul`, `isProjective_idObj`, `isInjective_idObj`, `isProjective_smulObj`, `isInjective_smulObj`, `sigmaHom`, `existsUnique_sigmaHom`, `enoughProjectives`, `enoughInjectives`, `isProjective_iff_isInjective`, `exactStructure_isFrobenius`, `projectiveExactStructure_isFrobenius`, `projectiveExactStructure_isProjective_iff`, `isNullHomotopicMonProj_iff_mem_projectiveStableIdeal` |
| Sec. 3, Prop. 3.4 (lines 449–456) | `CokernelEquivalence.lean` | `isGorensteinProjective_cokernelMod`, `cokernelToGorensteinProjective`, `stableCokernelToGorensteinProjective`, `stableMonGorensteinProjectiveEquivGorensteinProjective`, `stableMonGorensteinProjectiveEquivGorensteinProjective_isTriangulated` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/RingTheory/Gorenstein/SingularityTriangulated.lean` | 676 |
| `PaperLib/RingTheory/Gorenstein/SingularityRegularity.lean` | 1,130 |
| `Papers/arxiv-2405.16514/Basic.lean` | 1,343 |
| `Papers/arxiv-2405.16514/Frobenius.lean` | 1,293 |
| `Papers/arxiv-2405.16514/MatrixFactorization.lean` | 700 |
| `Papers/arxiv-2405.16514/CokernelEquivalence.lean` | 1,495 |
| `Papers/arxiv-2405.16514/Singularity.lean` | 816 |
| `Papers/arxiv-2405.16514.lean` | 143 |
