# Introenumerability, Autoreducibility, and Randomness (`arXiv:2402.08247v1`)

Lean 4 formalization of Ang Li, *Introenumerability, Autoreducibility, and Randomness* (`arXiv:2402.08247v1`).

## Source & Attribution

- **Title**: *Introenumerability, Autoreducibility, and Randomness*
- **Author(s)**: Ang Li
- **Copyright**: Copyright © 2023 Ang Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08247 (`arXiv:2402.08247v1`); DOI: https://doi.org/10.1017/jsl.2023.95; *Journal of Symbolic Logic* (published online 2023-12-12)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2402_08247/` live in `namespace Papers.arxiv_2402_08247` and are built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Set ℕ`, `ℕ → Bool`, `TauCeti.Enumeration`, `PaperLib.Computability.Enumeration.HyperEnumeration`, `PiNat.wordCylinder`, `Computability.fairCoinMeasure`, `Computability.IsMartinLofRandom`, `Computability.IsPrefixComplexRandom`, and `TauCeti.ArithmeticalHierarchy`).

- **Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**: Every module compiles with zero `sorry` and zero `axiom` declarations. All results in **Section 3 (Theorems 3.1–3.8)**, all of **Theorem 2.2**, **Remark 2.3**, **Lemma 2.4**, **Lemma 2.5**, **all clauses of Lemma 2.6** (`fairCoinMeasure_hyperCototal_eq_zero`, `setMeasure_hyperCototal_eq_zero`, `fairCoinMeasure_hyperCototalEDegree_eq_zero`, `fairCoinMeasure_cototalEDegree_eq_zero`, `fairCoinMeasure_uniformlyIntroenumerableEDegree_eq_zero`, and `fairCoinMeasure_introenumerableEDegree_eq_zero`), and the **first two arrows of Theorem 1.6** (cototal $\implies$ uniformly introenumerable $\implies$ introenumerable enumeration degrees) are proved directly and unconditionally under standard Lean axioms.
- **Explicit conditional hypothesis (`Computability.IntroenumerableToHyperCototalHypothesis`)**: The paper cites the unpublished manuscript of J. L. Goh, J. Jacobsen-Grocott, J. Miller, and M. Soskova (*Enumeration pointed trees*, `\cite{GJ-GMS}`) for the implication from introenumerable enumeration degrees to hyper-cototal enumeration degrees. That implication is defined as the canonical `Prop` predicate `Computability.IntroenumerableToHyperCototalHypothesis` in [PaperLib/Computability/Enumeration/HyperEnumeration.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Computability/TuringDegree/Enumeration/HyperEnumeration.lean) and passed explicitly as `(hGJ : Computability.IntroenumerableToHyperCototalHypothesis)` only to the third arrow of Theorem 1.6 (`hasHyperCototalEDegree_of_hasIntroenumerableEDegree` and `degree_hierarchy_relations`). Neither Lemma 2.6 (`Cor_mea`) nor any of Theorems 3.1–3.8 depends on `IntroenumerableToHyperCototalHypothesis`.
- **External literature remarks**: Remark 1.7 (citing `\cite{McCarthy}` and `\cite{GJ-GMS}` for strictness of solid arrows) and the Section 3 remark suspecting $\Pi^1_1$-completeness of uniformly introenumerable enumeration degrees are cited background commentary in the source paper without proofs and are left outside theorem targets.

## Module Overview & Source Correspondence

| Module | Source Section (`main.tex`, `arXiv:2402.08247v1`) | Main Formalized Results |
| :--- | :--- | :--- |
| [HyperEnumeration.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Computability/TuringDegree/Enumeration/HyperEnumeration.lean) | Section 1 background (`Def_hypc`, `\cite{GJ-GMS}`) | `IsTotalSet`, `IsCototal`, `HasCototalEDegree`, `IsUniformlyIntroenumerable`, `HasUniformlyIntroenumerableEDegree`, `IsIntroenumerable`, `HasIntroenumerableEDegree`, `hyperEnumOp`, `ceHyperEnumOp`, `HyperEnumerationReducible`, `HyperEnumerationEquiv`, `IsHyperCototal`, `HasHyperCototalEDegree`, Sanchis calculus, and `IntroenumerableToHyperCototalHypothesis` |
| [Papers/arxiv_2402_08247.lean](Papers/arxiv_2402_08247/) | Umbrella export | Re-exports all 9 paper modules |
| [Defs.lean](Papers/arxiv_2402_08247/Defs.lean) | Sections 1–3 | Cantor/set bridge (`setToSeq`, `seqToSet`, `setMeasure`), `clearBit`, `wordSpliceSet`, `IsPsiAutoreducible`, `IsLightfacePi0`, `IsWeaklyNRandom`, `IsNRandom` |
| [DegreeRelations.lean](Papers/arxiv_2402_08247/DegreeRelations.lean) | Section 1 (`Thm_rel`) & Lemma 2.5 | McCarthy's theorem (`Cototal → Uniformly Introenumerable`), `degree_hierarchy_relations`, `isHyperCototal_of_hasHyperCototalEDegree` |
| [AutoreducibilityMeasure.lean](Papers/arxiv_2402_08247/AutoreducibilityMeasure.lean) | Section 2 (`Thm_auto`, `Lem_hypauto`, `Cor_mea`) | Flip invariance, Cantor-space Lebesgue density, Theorem 2.2, Remark 2.3 (Vitali selector), Lemma 2.4, $\Pi^1_1$ coanalytic measurability, unconditional Lemma 2.6 clauses for hyper-cototal sets/e-degrees and cototal e-degrees |
| [ArithmeticalHierarchy.lean](Papers/arxiv_2402_08247/ArithmeticalHierarchy.lean) | Section 3 background | Borel measurability, countability (`countable_isLightfacePi0`), Boolean/quantifier closure, and $\Pi^0_2$/$\Pi^0_3$ builders |
| [RandomnessHierarchy.lean](Papers/arxiv_2402_08247/RandomnessHierarchy.lean) | Section 3 background (`Nies` Prop. 3.6.2) | Equivalence/hierarchy between $n$-randomness and weak $n$-randomness; `fairCoinMeasure_not_isWeaklyNRandom`; left-c.e. and $\Delta^0_n$ predicates |
| [LeftmostRandomness.lean](Papers/arxiv_2402_08247/LeftmostRandomness.lean) | Section 3 (Theorem 3.2 witness) | Leftmost path in $\Pi^0_1(O)$ trees; left-c.e. $1$-random witness (`exists_isMartinLofRandom_and_isLeftCESeq`) |
| [ArithmeticalRandomness.lean](Papers/arxiv_2402_08247/ArithmeticalRandomness.lean) | Section 3 (`Thm_2R` witness) | Universal $\Sigma^0_2$ test; left-$\emptyset'$-c.e. and $\Delta^0_3$ $2$-random witness (`exists_isNRandom_two_and_isLeftCEJumpSeq`) |
| [CototalRandomness.lean](Papers/arxiv_2402_08247/CototalRandomness.lean) | Section 3 (`Thm_W2R`, Thms 3.2–3.3, `Thm_2R`) | Theorems 3.1–3.4, positive enumeration jump `enumJump`, $\Sigma^0_2 \implies$ cototal e-degree (`sigma_two_hasCototalEDegree`), and the line-256 erratum counterexample & repair |
| [IntroenumerableRandomness.lean](Papers/arxiv_2402_08247/IntroenumerableRandomness.lean) | Section 2 (`Cor_mea`) & Section 3 (`Thm_W3R`, `Thm_intro`, `Thm_No1`, Thm 3.8) | Theorems 3.5–3.8, unconditional Lemma 2.6 measure-zero theorems for (uniformly) introenumerable e-degrees, and shared prefix-free compression theorem via `PrefixComplexity` and Schnorr's theorem |

## Verification

Built cleanly against Formal Papers with `lake build --no-ansi -q PaperLib.Computability.Enumeration.HyperEnumeration 'Papers.arxiv_2402_08247'`, `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms`. See [Formalization Notes](#formalization-notes) for the single display discrepancy observed in `arXiv:2402.08247v1`.

## Formalization Notes

1. **Section 3, Proof of Theorem 3.3 — implication connective in displayed set definition (`main.tex`, `arXiv:2402.08247v1`, line 256)**

   - **Compiled source statement**: In the proof of Theorem 3.3 (*Weakly 3-random sets do not have cototal e-degree*), the displayed identity at line 256 writes:
     $$\{A : A = \Gamma_e^{\overline{K_A}}\} = \{A : (\forall n)[(n \in A \to (\exists y)(\langle n, y \rangle \in \Gamma_e \to D_y \cap K_A = \emptyset)) \wedge (n \notin A \to (\forall y)(\langle n, y \rangle \in \Gamma_e \to D_y \cap K_A \neq \emptyset))]\}.$$
   - **Statement discrepancy**: Inside the existential quantifier $(\exists y)$ of the positive branch $n \in A \to \dots$, the connective is written as an implication ($\to$) rather than a conjunction ($\wedge$), unlike the corresponding display at line 231 in the proof of Theorem 3.1. When $\Gamma_e = \emptyset$ (a valid c.e. enumeration operator), the antecedent $\langle n, y \rangle \in \Gamma_e$ is false for all $n$ and $y$, so taking any $y$ (e.g., $y = 0$) makes $(\exists y)(\langle n, y \rangle \in \Gamma_e \to D_y \cap K_A = \emptyset)$ vacuously true for every $A \subseteq \omega$. Thus, for $\Gamma_e = \emptyset$, the right-hand side evaluates to the entire Cantor space $2^\omega$ (of fair-coin measure $1$), whereas the left-hand side $\{A : A = \Gamma_e^{\overline{K_A}}\}$ is the singleton $\{\emptyset\}$ (of fair-coin measure $0$).
   - **Lean counterexample**: `Papers.arxiv_2402_08247.line256_implication_counterexample` in [CototalRandomness.lean](Papers/arxiv_2402_08247/CototalRandomness.lean) constructs an index `e : ℕ` with `ceSet e = ∅` and proves on canonical Cantor space `ℕ → Bool` and c.e. enumeration operators `ceEnumOp` / `enumJump` that the printed right-hand set equals `Set.univ` while `{X : ℕ → Bool | seqToSet X = ceEnumOp e (enumJump (seqToSet X))ᶜ}` equals `{fun _ ↦ false}`.
   - **Repaired identity**: Replacing `→` with `∧` inside the existential quantifier yields the true identity proved in `Papers.arxiv_2402_08247.setOf_seqToSet_eq_ceEnumOp_compl_enumJump_eq` (and used in `isLightfacePi0_three_setOf_seqToSet_eq_ceEnumOp_compl_enumJump` for the formal proof of Theorem 3.3).
