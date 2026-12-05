# ProofCloud: A Proof Retrieval Engine for Verified Proofs in Higher Order Logic (`arXiv:2412.20947v1`)

Lean 4 formalization of the formal logical systems, OpenTheory inference kernels, Dedukti translation, and proof/package dependency analyses from *ProofCloud: A Proof Retrieval Engine for Verified Proofs in Higher Order Logic* by Shuai Wang (`arXiv:2412.20947v1`).

## Source & Attribution

- **Title**: *ProofCloud: A Proof Retrieval Engine for Verified Proofs in Higher Order Logic*
- **Author(s)**: Shuai Wang
- **Copyright**: Copyright © 2024 Shuai Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.20947v1 (`arXiv:2412.20947v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The source preprint (`arXiv:2412.20947v1`, UITP 2016) is a system-description paper with no numbered theorem environments. This formalization captures the formal mathematical systems and structural specifications defined in the compiled manuscript (`main.tex`):

1. **Polymorphic HOL Light / OpenTheory syntax and typing** (Section 1, `main.tex:1124-1137`): types, terms, type substitution, capture-avoiding term substitution, and typing preservation.
2. **OpenTheory version 5 and version 6 inference kernels** (Section 2 Table 1, `main.tex:1159-1172`; Section 4.1 Table 2, `main.tex:1257-1291`): both kernels registered as `Cslib.Logic.InferenceSystem` instances, exact conservativity/derivability equivalence (`derivableV6_iff_derivableV5`), strict proof-size compactness of `sym`/`trans`/`proveHyp` in v6 over v5, and choice-freedom preservation across v5/v6 translation.
3. **Standard set-theoretic HOL semantics, soundness, and consistency**: semantic interpretation of OpenTheory v5 and v6 rules, soundness proofs (`soundness_v5`, `soundness_v6`), and unconditional consistency via a concrete model `standardModel` of `Signature.base`.
4. **Dedukti ($\lambda\Pi$-calculus Modulo) and the Holide 2 translation** (Section 4.2, `main.tex:1294-1314`): Church–Rosser confluence of $\beta$-reduction combined with the Holide rewrite rule `term (arr A B) ⇝ Π _ : term A. term B`, well-typedness of `Sym`/`Trans`/`ProveHyp`, base Holide 1 eliminability (definability without v6 constants), and—scoped to binder-free HOL terms (`isFirstOrder = true`) and the 7-rule equational/propositional `CoreProofV6` fragment—type preservation (soundness) of the Holide 2 proof translation and bijectivity onto its syntactic Dedukti image (see `## Formalization Notes`).
5. **ProofCloud classicality tracking and Figure 3 package dependency graph** (Section 3, `main.tex:1182`; Section 4 & Figure 3, `main.tex:1211-1253`): classical vs. constructive proof classification, origin-of-classicism sets, exact package partition and proportions, general finite-DAG topological load-order equivalence, and acyclicity, well-foundedness, unique `base`-root property, and explicit valid topological load order for the 9 OpenTheory packages in Figure 3.

**Non-mathematical sections out of theorem scope**: Section 5 (`main.tex:1316-1356`, empirical proof-checking timing and article-size measurements across six OpenTheory packages) and Appendix A (`main.tex:1395-1465`, Swiftype webpage attribute schema) describe empirical benchmarks and web-interface fields rather than mathematical definitions or claims.

## Upstream Libraries Reused

- **`Cslib`**: `Cslib.Logic.InferenceSystem` (`Cslib.Foundations.Logic.InferenceSystem.Defs`) is instantiated directly by `OpenTheoryV5System` and `OpenTheoryV6System`.
- **`Mathlib`**: `Finset`, `Fintype`, `Finite.exists_ne_map_eq_of_infinite`, `Relation.ReflTransGen`, `Relation.TransGen`, `Relation.EqvGen`, `ℚ` order/field lemmas, and `List` utilities.

## Modules

| Module | Contents | Source Reference |
| --- | --- | --- |
| `Papers.arxiv_2412_20947.HOLSyntax` | Polymorphic HOL types/terms, capture-avoiding substitution, `HasType`, uniqueness and substitution preservation | Section 1 (`main.tex:1124-1137`) |
| `Papers.arxiv_2412_20947.OpenTheoryKernel` | `ProofV5`, `ProofV6`, `Cslib.Logic.InferenceSystem` instances, v5/v6 equivalence, compactness, choice-freedom | Sections 2 & 4.1 (`main.tex:1159-1172, 1257-1291`) |
| `Papers.arxiv_2412_20947.HOLSemantics` | `HOLModel`, `evalTy`, `evalTm`, `soundness_v5`, `soundness_v6`, `standardModel`, `consistency_v5`, `consistency_v6` | Sections 1–2 & 4.1 |
| `Papers.arxiv_2412_20947.DeduktiCalculus` | $\lambda\Pi$-calculus Modulo, `DkParRed`, `dkConv_church_rosser`, `dkConv_pi_inj`, `DkHasType`, inversion, `dkHasType_closeVar` | Section 4.2 (`main.tex:1294-1314`) |
| `Papers.arxiv_2412_20947.HolideSignatures` | Holide 1/2 signatures (`dkSymTy`, `dkTransTy`, `dkProveHypTy`), base Holide 1 eliminability (`dkSymDef`, `dkTransDef`, `dkProveHypDef`), Section 4.2 typo witnesses | Section 4.2 (`main.tex:1301-1314`) |
| `Papers.arxiv_2412_20947.DeduktiTranslation` | `translateTy`, `translateTm`, `CoreProofV6`, `translateCoreProof`, type-preservation soundness and `holideRuleEncode_bijective` (binder-free `CoreProofV6` fragment) | Section 4.2 (`main.tex:1297-1314`) |
| `Papers.arxiv_2412_20947.ProofCloudAnalysis` | `ProofRepo`, classicality/origin-of-classicism theorems, `sampleProofRepo_classification`, Figure 3 9-package DAG and topological load order | Sections 3 & 4, Figure 3 (`main.tex:1182, 1211-1253`) |
| `Papers.arxiv_2412_20947` | Top-level re-export umbrella module | Whole paper |

## Source-to-Lean Mapping

| Paper Item (`main.tex`) | Lean Declaration (`namespace Papers.arxiv_2412_20947`) |
| --- | --- |
| §1 HOL Light syntax table (`L1124–1137`) | `TyOp`, `Ty`, `ConstName`, `Tm`, `Signature`, `HasType`, `HasType.unique`, `HasType.subst` |
| §2 Table 1 OpenTheory v5 kernel (`L1159–1172`) | `ProofV5`, `OpenTheoryV5System`, `ProofV5.wellTyped`, `soundness_v5`, `consistency_v5` |
| §4.1 Table 2 OpenTheory v6 kernel (`L1257–1291`) | `ProofV6`, `OpenTheoryV6System`, `ProofV6.wellTyped`, `soundness_v6`, `consistency_v6` |
| §4.1 v5/v6 conservativity & compactness (`L1259`) | `derivableV6_iff_derivableV5`, `proofSize_sym_v6_lt_v5`, `proofSize_trans_v6_lt_v5`, `proofSize_proveHyp_v6_lt_v5`, `ProofV5.usesChoice_toV6_eq_false`, `ProofV6.usesChoice_toV5_eq_false` |
| §4.2 Holide 2 Dedukti calculus & signatures (`L1294–1314`) | `DkTerm`, `DkParRed`, `dkConv_church_rosser`, `holideSig`, `dkSymTy_wellTyped`, `dkTransTy_wellTyped`, `dkProveHypTy_wellTyped` |
| §4.2 Base Holide 1 eliminability (`L1309–1314`) | `dkProveHypDef_wellTyped`, `dkTransDef_wellTyped`, `dkSymDef_wellTyped` |
| §4.2 Holide 2 translation soundness & bijectivity (`L1297–1314`, binder-free `CoreProofV6` fragment) | `translateTy_wellTyped`, `translateTy_injective`, `translateTm_wellTyped`, `translateTm_injective`, `translateCoreProof_wellTyped`, `holideRuleEncode_bijective` |
| §3 ProofCloud classicality & origins (`L1182`) | `ProofRepo`, `ProofRepo.IsClassical`, `ProofRepo.IsConstructive`, `ProofRepo.classicalOrigins`, `ProofRepo.isConstructive_iff_no_choice_and_deps_constructive`, `ProofRepo.classical_plus_constructive_card`, `ProofRepo.classicalRatio_mem_Icc`, `sampleProofRepo_classification` |
| §4 & Figure 3 package dependency DAG (`L1211–1253`) | `OpenTheoryPackage`, `openTheoryDep`, `openTheoryPackage_card`, `openTheoryDep_edge_count`, `openTheoryDep_acyclic`, `openTheoryDep_wellFounded`, `openTheoryDep_base_minimal`, `openTheoryDep_depends_on_base`, `openTheoryLoadOrder_valid`, `acyclic_of_complete_validLoadOrder`, `exists_complete_validLoadOrder_of_acyclic` |

## Formalization Notes

During formalization of Section 4.2 (`arXiv:2412.20947v1`), two small typographical slips in the printed Dedukti equations were identified and repaired, with compiling ill-typedness witnesses for the literal printed expressions verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and one scope restriction in the Dedukti proof-translation theorems is noted below:

1. **Printed `Sym` signature (`main.tex:1310`, `arXiv:2412.20947v1`)**: The manuscript writes
   `Sym : Π α:type. Π x, y: term α. proof (eq bool x y) → proof (eq bool y x)`, passing `bool` instead of `α` to `eq`. Because `x, y : term α` cannot match `term bool` for a polymorphic type variable `α`, `Papers.arxiv_2412_20947.printed_sym_ty_not_wellTyped` proves that the literal printed type `dkSymTyPrinted` is ill-typed in Dedukti. The formalization repairs the signature to `dkSymTy` (`eq α x y` and `eq α y x`), which is verified well-typed in `dkSymTy_wellTyped`, definable in base Holide 1 in `dkSymDef_wellTyped`, and used in `translateCoreProof_wellTyped`.
2. **Printed `proveHyp` translation clause (`main.tex:1304`, `arXiv:2412.20947v1`)**: The manuscript writes
   `|proveHyp| = ProveHyp |x| |y| |D_1| (λ x : ||ψ||. |D_2|)` for hypotheses `Γ ⊢ φ` and `Δ ⊢ ψ`, abstracting the fourth argument over `proof |ψ|` rather than `proof |φ|` (and printing `|x| |y|` for `|φ| |ψ|`). Since `ProveHyp` has type `Π x, y : term bool. proof x → (proof x → proof y) → proof y` (`main.tex:1313`), abstracting over `proof |ψ|` fails to typecheck whenever `φ ≠ ψ`. `Papers.arxiv_2412_20947.printed_proveHyp_term_not_wellTyped` proves this ill-typedness witness in Dedukti, while `repaired_proveHyp_term_wellTyped` and `translateCoreProof_wellTyped` verify the repaired clause abstracting over `proof |φ|`.
3. **Scope of the Holide 2 translation theorems (`Papers/arxiv_2412_20947/DeduktiTranslation.lean`, Section 4.2)**: Although `translateTm` is defined for all HOL term constructors (including `.abs`), the metatheorems `translateTm_wellTyped`, `translateTm_injective`, `translateCoreProof_wellTyped`, and `holideRuleEncode_bijective` are proved for binder-free HOL terms (`Tm.isFirstOrder = true` / `CoreProofV6.isFirstOrder = true`) and the 7-rule equational/propositional `CoreProofV6` fragment (`refl`, `assume`, `eqMp`, `appThm`, `sym`, `trans`, `proveHyp`), covering the three explicit Holide 2 proof-rule equations printed in Section 4.2 (`main.tex:1301-1305`). Higher-order $\lambda$-abstractions (`.abs`) and the remaining `ProofV6` rules (`absThm`, `deductAntisym`, `subst`, `betaConv`, `defineConst`, and the updated `defineTypeOp` translation referenced in Section 4.2), together with standalone well-typedness lemmas for `dkAbsThmTy` and `dkDeductAntisymTy` in `Papers/arxiv_2412_20947/HolideSignatures.lean`, are not included in the `CoreProofV6` translation theorems.
