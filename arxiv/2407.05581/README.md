# Symmetric Biderivations on Complex Semisimple Lie Algebras (`arXiv:2407.05581v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Shiyuan Liu, Dong Liu, and Yueqiang Zhao,
*Symmetric Biderivations on Complex Semisimple Lie Algebras* (`arXiv:2407.05581v1`,
`main.tex`, 910 compiled lines), proved with zero
`sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Symmetric Biderivations on Complex Semisimple Lie Algebras*
- **Author(s)**: Liu Shiyuan, Liu Dong, Zhao Yueqiang
- **Copyright**: Copyright © 2024 Liu Shiyuan, Liu Dong, Zhao Yueqiang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.05581 (`arXiv:2407.05581v1`); arXiv math.RT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Coverage**: All 20 compiled statements (definitions, lemmas, propositions,
  theorems, and corollaries) across Sections 2, 3, and 4.1–4.6 of `main.tex` are
  formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` Lie (super)algebra
  carriers (`LieAlgebra.IsSemisimple`, `LieAlgebra.IsKilling`, `LieDerivation`,
  `IsSl2Triple`, `LieAlgebra.SpecialLinear.sl`, `LieAlgebra.Symplectic.sp`,
  `LieAlgebra.Orthogonal.so`, `LieAlgebra.SemiDirectSum`, `DualNumber`,
  `LieAlgebra.AbelianLie`, and `Superalgebra.LieSuperalgebra`), together with
  concrete non-vacuity witnesses for every application family (including the
  `8`-dimensional classical simple Lie superalgebra `sl(2|1)`) and compiling
  counterexamples + sharp repairs for the statement discrepancies in Section 2
  and Section 4.5 (see `## Formalization Notes` below).

## Module Map

- [Papers/arxiv_2407_05581.lean](Papers/arxiv_2407_05581/): root umbrella exporting all
  formalization modules.
- [Defs.lean](Papers/arxiv_2407_05581/Defs.lean): Whitehead's first lemma, Weyl complete
  reducibility bridges, module-valued Lie biderivations (`IsBiderivation`,
  `IsSymmetricBiderivation`, `IsSkewSymmetricBiderivation`), symmetric/skew-symmetric
  decomposition, Brešar–Zhao's skew-symmetric structure theorem,
  Lemma 4.1, Proposition 4.2, `IsFaithfulModule`, and
  the `sl₂(ℂ)` adjoint counterexample `sl2_adjoint_bracket_isBiderivation_ne_zero`.
- [Sl2Biderivations.lean](Papers/arxiv_2407_05581/Sl2Biderivations.lean): repaired Lemma 2.3,
  repaired Corollary 2.4, and vanishing on arbitrary `sl₂` triples.
- [Sl2VermaCounterexample.lean](Papers/arxiv_2407_05581/Sl2VermaCounterexample.lean): Verma module `M(-2)`
  counterexample `sl2_verma_negTwo_isIrreducible_symmetricBiderivation_ne_zero` showing
  that finite-dimensionality of `V` is essential in Lemma 2.3.
- [MainResult.lean](Papers/arxiv_2407_05581/MainResult.lean): Section 3 Cartan/highest-weight/lowest-weight
  proofs of Proposition 3.1, Theorem 3.2,
  Corollary 3.3, and Corollary 3.4.
- [FaithfulReduction.lean](Papers/arxiv_2407_05581/FaithfulReduction.lean): Section 4.1 faithful-module
  criteria — Proposition 4.3, Theorem 4.4, and
  Theorem 4.5.
- [Applications.lean](Papers/arxiv_2407_05581/Applications.lean): Section 4.2 classification of symmetric
  biderivations on `1`-dimensional central extensions `g = g₀ ⊕ ℂ c`, reductive Lie
  algebras (`HasCentralRadical`) with `finrank ℂ (center ℂ g) = 1`, and direct
  products `g₀ × LieAlgebra.AbelianLie ℂ`, plus the `sl₂(ℂ) × ℂ` non-vacuity witness.
- [TakiffApplications.lean](Papers/arxiv_2407_05581/TakiffApplications.lean): Section 4.3 vanishing of
  symmetric biderivations on Takiff algebras
  `(ℂ[X] ⧸ Ideal.span {X ^ 2}) ⊗[ℂ] g ≃ DualNumber ℂ ⊗[ℂ] g`, with non-semisimplicity
  witness on `DualNumber ℂ ⊗[ℂ] sl (Fin 2) ℂ`.
- [Heisenberg.lean](Papers/arxiv_2407_05581/Heisenberg.lean): general-rank Heisenberg Lie algebras `H_l`
  (`HeisenbergAlg`) and shared symplectic/semidirect lemmas for Sections 4.4–4.5.
- [OscillatorApplications.lean](Papers/arxiv_2407_05581/OscillatorApplications.lean): Section 4.4 vanishing
  of symmetric biderivations on symplectic oscillator algebras
  `SymplecticOscillator l ℂ = sp_{2n}(ℂ) ⋉ H_n`, with rank-`2` witness.
- [SchrodingerApplications.lean](Papers/arxiv_2407_05581/SchrodingerApplications.lean): Section 4.5
  faithful tensor-product construction of the `(n + 1)`-dimensional Schrödinger Lie
  algebra `SchrodingerAlg l ℂ = (sl₂(ℂ) ⊕ so_n(ℂ)) ⋉ H_n` (`schrodingerToSp`,
  `schrodingerDeriv`), repaired vanishing of symmetric biderivations for `n ≠ 2`
  (`symmetric_biderivation_schrodinger_eq_zero`,
  `symmetric_biderivation_schrodinger_adjoint_eq_zero`), the `n = 2` counterexample
  (`schrodinger_fin_two_counterexample`), rank-`1` and rank-`3` non-vacuity witnesses
  (`oscillator_fin_one_witness`, `schrodinger_fin_three_witness`), and degeneration of
  the literal `sp_{2n}` print (`sl2_prod_sp_heisenbergDeriv_eq_snd`).
- [SuperBiderivations.lean](Papers/arxiv_2407_05581/SuperBiderivations.lean): Section 4.6 graded
  super-biderivations (`IsSuperBiderivation`), super-symmetric biderivations
  (`IsSymmetricSuperBiderivation`), scoped even-part instances, and the main Section 4.6
  vanishing theorem (`symmetric_superBiderivation_eq_zero`).
- [ClassicalSuperStructure.lean](Papers/arxiv_2407_05581/ClassicalSuperStructure.lean): simple and classical
  simple Lie superalgebras (`IsSimpleLieSuperalgebra`,
  `IsClassicalSimpleLieSuperalgebra`), reductivity of the even part
  (`hasCentralRadical_even_of_isClassicalSimple`), and central-weight/bracket
  structure of `Z_{ℒ 1}([ℒ 0, ℒ 0])`.
- [ClassicalSuperBiderivations.lean](Papers/arxiv_2407_05581/ClassicalSuperBiderivations.lean): proof that
  `Z_{ℒ 1}([ℒ 0, ℒ 0]) = ⊥` (`maxTrivSubmodule_derivedSeries_even_odd_eq_bot`) and the
  Section 4.6 Corollary (`symmetric_superBiderivation_classicalSimple_eq_zero`) for all
  finite-dimensional complex classical simple Lie superalgebras.
- [Sl21Superalgebra.lean](Papers/arxiv_2407_05581/Sl21Superalgebra.lean): explicit supertrace-zero `(2|1) × (2|1)`
  matrix construction and `8`-element homogeneous basis of `sl(2|1)`.
- [ClassicalSuperWitness.lean](Papers/arxiv_2407_05581/ClassicalSuperWitness.lean): proof of simplicity and
  classical simplicity of `sl(2|1)` with nontrivial even center `ℂ Z`, witnessing
  joint non-vacuity of the Section 4.6 results.

## Formalization Notes

### 1. Missing `symmetric` Hypothesis in Lemma 2.3 and Corollary 2.4

- **Source location**: `main.tex`, Lemma 2.3 (,
  lines 251–253) and Corollary 2.4 (, lines 257–266), `arXiv:2407.05581v1`.
- **Source statement**: Both Lemma 2.3 and Corollary 2.4 state that *all biderivations*
  from $\mathfrak{sl}_2(\mathbb{C})$ into an irreducible (resp. finite-dimensional)
  $\mathfrak{sl}_2(\mathbb{C})$-module $V$ are trivial, omitting the qualifier *symmetric*
  (which is assumed in the proof of Corollary 2.4 on line 265).
- **Counterexample**: Viewing $\mathfrak{sl}_2(\mathbb{C})$ as its own $3$-dimensional
  irreducible adjoint module, the Lie bracket $(x, y) \mapsto [x, y]$ is a nonzero
  skew-symmetric biderivation. Formalized as
  `Papers.arxiv_2407_05581.sl2_adjoint_bracket_isBiderivation_ne_zero` in
  [Defs.lean](Papers/arxiv_2407_05581/Defs.lean).
- **Repaired formalization**: Adding `IsSymmetricBiderivation δ` (together with
  finite-dimensionality in Lemma 2.3; see Item 2 below) yields
  `Papers.arxiv_2407_05581.symmetric_biderivation_sl2_eq_zero_of_isIrreducible` and
  `Papers.arxiv_2407_05581.symmetric_biderivation_sl2_eq_zero` in
  [Sl2Biderivations.lean](Papers/arxiv_2407_05581/Sl2Biderivations.lean), from which all downstream Section 3–4
  theorems follow in full.

### 2. Missing Finite-Dimensionality Hypothesis in Lemma 2.3

- **Source location**: `main.tex`, Lemma 2.3 (,
  lines 251–253, citing `\cite{Wang22}`), `arXiv:2407.05581v1`.
- **Source statement**: States only *"Let $V$ be an irreducible $\mathfrak{sl}_2(\mathbb{C})$-module"*
  without assuming $\dim V < \infty$.
- **Counterexample**: Even for symmetric biderivations, an infinite-dimensional
  irreducible $\mathfrak{sl}_2(\mathbb{C})$-module can admit nonzero symmetric
  biderivations. Specifically, on the irreducible Verma module $M(-2)$ realized on
  $\mathbb{C}[X]$ (`Polynomial ℂ`), the bilinear map $\delta(x, y)$ sending $(E, F) \mapsto 1$
  (with $E$ and $F$ the standard Chevalley generators) is a nonzero symmetric biderivation.
  Formalized as
  `Papers.arxiv_2407_05581.sl2_verma_negTwo_isIrreducible_symmetricBiderivation_ne_zero`
  in [Sl2VermaCounterexample.lean](Papers/arxiv_2407_05581/Sl2VermaCounterexample.lean).
- **Repaired formalization**: Adding `[FiniteDimensional ℂ V]` (which holds at the sole
  invocation site in Corollary 2.4) yields
  `Papers.arxiv_2407_05581.symmetric_biderivation_sl2_eq_zero_of_isIrreducible` in
  [Sl2Biderivations.lean](Papers/arxiv_2407_05581/Sl2Biderivations.lean).

### 3. Section 4.5 Schrödinger Algebra: `sp_{2n}` Misprint for `so_n` and `n = 2` Exception

- **Source location**: `main.tex`, Section 4.5 (lines 656–664,
  citing `\cite{LLW}`), `arXiv:2407.05581v1`.
- **Source statement**: Section 4.5 recalls the $(n + 1)$-dimensional Schrödinger Lie algebra
  $\mathcal{S}_n$ following `[LLW]` and prints $\mathcal{S}_n = (\mathfrak{sl}_2(\mathbb{C})
  \oplus \mathfrak{sp}_{2n}(\mathbb{C})) \ltimes H_n$ on line 658 without specifying the action
  on $H_n = \mathbb{C}^{2n} \oplus \mathbb{C} z$, then claims for all $n$ that $\mathfrak{g}_0$
  is semisimple, $Z_{\mathcal{S}_n}(\mathfrak{g}_0) = \mathbb{C} z$, $\mathcal{S}_n$ is
  perfect, and all symmetric biderivations of $\mathcal{S}_n$ are trivial (Theorem on lines
  662–664).
- **Degeneration of the literal `sp_{2n}` print**: Any Lie homomorphism
  $\mathfrak{sl}_2(\mathbb{C}) \oplus \mathfrak{sp}_{2n}(\mathbb{C}) \to \mathrm{Der}(H_n)$
  extending the standard $\mathfrak{sp}_{2n}(\mathbb{C})$-action and annihilating $z$ must
  vanish identically on $\mathfrak{sl}_2(\mathbb{C})$, degenerating to the direct product
  $\mathfrak{sl}_2(\mathbb{C}) \times (\mathfrak{sp}_{2n}(\mathbb{C}) \ltimes H_n)$. Proved as
  `Papers.arxiv_2407_05581.sl2_prod_sp_heisenbergDeriv_eq_snd` in
  [SchrodingerApplications.lean](Papers/arxiv_2407_05581/SchrodingerApplications.lean).
- **Genuine Schrödinger algebra and `n = 2` counterexample**: The genuine $(n + 1)$-dimensional
  Schrödinger Lie algebra of `[LLW]` is $\mathcal{S}_n = (\mathfrak{sl}_2(\mathbb{C}) \oplus
  \mathfrak{so}_n(\mathbb{C})) \ltimes H_n$ acting on $\mathbb{C}^{2n} \cong \mathbb{C}^2
  \otimes \mathbb{C}^n$ via the faithful embedding `(A, B) ↦ A ⊗ I_n + I₂ ⊗ B` into
  $\mathfrak{sp}_{2n}(\mathbb{C})$ (`SchrodingerAlg l ℂ`). At $n = 2$, $\mathfrak{so}_2(\mathbb{C})
  \cong \mathbb{C} J$ is $1$-dimensional abelian, so $\mathfrak{sl}_2(\mathbb{C}) \oplus
  \mathfrak{so}_2(\mathbb{C})$ is not semisimple, $\mathcal{S}_2$ is not perfect,
  $Z_{\mathcal{S}_2}(\mathfrak{sl}_2(\mathbb{C}) \oplus \mathfrak{so}_2(\mathbb{C})) \neq
  Z(\mathcal{S}_2)$, and $\delta(x, y) = \pi_J(x)\pi_J(y)\,z$ is a nonzero symmetric
  biderivation of $\mathcal{S}_2$. Formalized as
  `Papers.arxiv_2407_05581.schrodinger_fin_two_not_perfect`,
  `Papers.arxiv_2407_05581.schrodinger_fin_two_symmetricBiderivation_ne_zero`, and
  `Papers.arxiv_2407_05581.schrodinger_fin_two_counterexample` in
  [SchrodingerApplications.lean](Papers/arxiv_2407_05581/SchrodingerApplications.lean).
- **Repaired formalization**: Adding the sharp hypothesis `Fintype.card l ≠ 2` (i.e. $n = 1$
  or $n \ge 3$) yields `isSemisimple_sl2_prod_so`, `derivedSeries_schrodinger_eq_top`,
  `maxTrivSubmodule_schrodinger_eq_center`, `symmetric_biderivation_schrodinger_eq_zero`, and
  `symmetric_biderivation_schrodinger_adjoint_eq_zero`, witnessed at $n = 1$
  (`oscillator_fin_one_witness`) and $n = 3$ (`schrodinger_fin_three_witness`) in
  [SchrodingerApplications.lean](Papers/arxiv_2407_05581/SchrodingerApplications.lean).

### 4. Minor Typographical Slips Corrected Transparently

- `main.tex:240` prints `\delta(x, y) = \delta(y, x)` for both symmetric and skew-symmetric
  biderivations; `IsSkewSymmetricBiderivation` uses `δ x y = -δ y x`.
- `main.tex:471` (Proposition 4.3, ) prints `\delta(\cdot, v) : V \to U`
  instead of `W \to U`; `bilinear_eq_zero_of_isLieModuleHom_of_isFaithful` uses the
  domain `W` (and drops the unused finite-dimensionality assumption on `W`).
- `main.tex:528` (Theorem 4.5, ) writes `for all y \in \Fg` instead of
  `y \in \Fg_0` in the definition of `Z_\Fg(\Fg_0)`.
- `main.tex:590` (Section 4.2 Theorem) prints `y + \mu_1 c` instead of `y + \mu_2 c` on the
  left-hand side (matching line 583).
- `main.tex:741` (proof of Section 4.6 Theorem) cites Proposition 4.3
  where Proposition 3.1 applies
  (`bilinear_eq_zero_of_isLieModuleHom_of_isLieDerivation`), before invoking Proposition 4.3
  at line 765.
