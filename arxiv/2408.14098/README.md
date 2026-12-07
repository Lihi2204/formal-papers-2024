# Formalization of `arXiv:2408.14098`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peiyu Zhang, Yiwen Shi, Dajun Liu, Li Wang, and Jiaqun Wei,
*"Quotients of extriangulated categories induced by selforthogonal subcategories"*
(`arXiv:2408.14098`).

All theorems, propositions, lemmas, corollaries, and counterexamples are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using canonical `ExtriangulatedStructure`,
`ObjectProperty` approximation, `MorphismIdeal` quotient, and finitely presented functor carriers.
Four statement discrepancies in the source manuscript are formally repaired and accompanied by
compiling counterexamples on small abelian representation categories (see
[Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Quotients of extriangulated categories induced by selforthogonal subcategories*
- **Author(s)**: Peiyu Zhang, Yiwen Shi, Dajun Liu, Li Wang, Jiaqun Wei
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2408.14098 (`arXiv:2408.14098v1`); arXiv math.RA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [Papers/arxiv_2408_14098.lean](Papers/arxiv_2408_14098/): Root export module importing all submodules.
- [Defs.lean](Papers/arxiv_2408_14098/Defs.lean): Ideal quotients, coherent functor categories, inflations/deflations,
  `[NP, Corollary 3.16]` biproduct gluing (`isInflation_biprod_lift`, `isDeflation_biprod_desc`),
  projective/injective objects, exactness/coexactness, selforthogonality, strong finiteness,
  cluster-tilting subcategories, and Remark 2.10 (`[ZZ1, Remark 2.9]`:
  `isStronglyContravariantlyFinite_iff`, `isStronglyCovariantlyFinite_iff`,
  `isStronglyFunctoriallyFinite_iff`).
- [LeftQuotientBasic.lean](Papers/arxiv_2408_14098/LeftQuotientBasic.lean): Proposition 3.1
  (`instHasWeakKernelsStableQuotient`, `abelianModStableQuotient`), the left admissible
  subcategory `leftAdmissibleSubcat`, the restricted extension functor `leftExtFunctorH`, and
  Lemma 3.2 (`leftExtFunctorH_exact`, `isFinitelyPresented_leftExtFunctorH_obj`).
- [LeftQuotientEquiv.lean](Papers/arxiv_2408_14098/LeftQuotientEquiv.lean): Corestriction `leftExtFunctorH_mod`,
  descended functor `leftExtFunctorF`, Theorem 3.3 (`isEquivalence_leftExtFunctorF`),
  Corollary 3.4 (`isEquivalence_leftExtFunctorF_projectiveSubcat`), and the cluster-tilting and
  abelianness corollaries (`leftAdmissibleSubcat_eq_top_of_isClusterTilting`,
  `isEquivalence_clusterTilting_quotient`, `abelian_leftQuotient`).
- [RightQuotientBasic.lean](Papers/arxiv_2408_14098/RightQuotientBasic.lean): The right admissible subcategory
  `rightAdmissibleSubcat`, the cosyzygy subcategory `cosyzygySubcat`, the restricted Hom functor
  `rightHomFunctorK`, Lemma 4.1 (`rightHomFunctorK_exact`,
  `isFinitelyPresented_rightHomFunctorK_obj`), and the descended functor `rightHomFunctorG`.
- [RightQuotientEquiv.lean](Papers/arxiv_2408_14098/RightQuotientEquiv.lean): Theorem 4.2 (`isEquivalence_rightHomFunctorG`),
  the cosyzygy characterization corollary (`cosyzygySubcat_eq_setOf_hom_zero`), and the injective
  specialization (`rightAdmissibleSubcat_injectiveSubcat_iff`,
  `isEquivalence_rightHomFunctorG_injectiveSubcat`).
- [MainTheorem.lean](Papers/arxiv_2408_14098/MainTheorem.lean): Theorem 1.1 (`main_theorem_left`, `main_theorem_right`,
  `main_theorem`).
- [CounterexampleModels.lean](Papers/arxiv_2408_14098/CounterexampleModels.lean), [RetractErrata.lean](Papers/arxiv_2408_14098/RetractErrata.lean),
  [ErrataCounterexample.lean](Papers/arxiv_2408_14098/ErrataCounterexample.lean): Concrete small abelian models
  (`FinBoolProd` and `RepA3`), standing non-vacuity (`standing_hypotheses_nonvacuous`), and
  disproofs/counterexamples for the four repaired statement discrepancies.

## Statement Coverage

All formalizable definitions, lemmas, propositions, theorems, and corollaries in
`main.tex` (`arXiv:2408.14098v1`) are covered:

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2408_14098`) | Status |
| :--- | :--- | :--- |
| Theorem 1.1 (lines 129–135) | `main_theorem_left`, `main_theorem_right`, `main_theorem` | Repaired `U`-coexact / `V`-exact hypotheses |
| Section 2 Extriangulated Preliminaries (lines 151–365) | `IsInflation`, `IsDeflation`, `isInflation_biprod_lift`, `isDeflation_biprod_desc`, `IsProjective`, `IsInjective`, `HasEnoughProjectives`, `HasEnoughInjectives`, `IsExactOn`, `IsCoexactOn` | Faithful on `ExtriangulatedStructure` (surjectivity formulation; see Formalization Notes) |
| Section 2 Strong Finiteness (lines 379–391) | `IsStronglyContravariantlyFiniteIn`, `IsStronglyCovariantlyFiniteIn`, `IsStronglyContravariantlyFinite`, `IsStronglyCovariantlyFinite`, `IsStronglyFunctoriallyFinite` | Faithful |
| Remark 2.10 (`[ZZ1, Remark 2.9]`, lines 394–405) | `isStronglyContravariantlyFinite_iff`, `isStronglyCovariantlyFinite_iff`, `isStronglyFunctoriallyFinite_iff` | Repaired retract closure (`remark2_9_requires_retract_closure`) |
| Proposition 3.1 (lines 445–488) | `instHasWeakKernelsStableQuotient`, `abelianModStableQuotient` | Faithful |
| Section 3 `X^U_L`, `ℍ`, `𝔽` (lines 492–509) | `leftAdmissibleSubcat`, `le_leftAdmissibleSubcat`, `ext_eq_zero_of_mem_leftAdmissibleSubcat`, `leftExtFunctorH`, `leftExtFunctorF_Mod`, `leftExtFunctorF` | Repaired `IsCoexactOn S U` (`leftAdmissible_u_exact_counterexample`) |
| Lemma 3.2 (lines 512–541) | `leftExtFunctorH_exact`, `isFinitelyPresented_leftExtFunctorH_obj` | Faithful on repaired `X^U_L` |
| Theorem 3.3 (lines 547–624) | `isEquivalence_leftExtFunctorF` | Faithful on repaired `X^U_L` |
| Corollary 3.4 (`[ZZ1, Theorem 3.4]`, lines 629–632) | `isEquivalence_leftExtFunctorF_projectiveSubcat` | Faithful |
| Section 3 Cluster-Tilting & Abelian Corollaries 3.5–3.6 (lines 634–657) | `IsClusterTilting`, `leftAdmissibleSubcat_eq_top_of_isClusterTilting`, `isEquivalence_clusterTilting_quotient`, `abelian_leftQuotient` | Faithful |
| Section 4 `X^R_V`, `Ω⁻¹_V X`, `𝕂`, `𝔾` (lines 675–712) | `rightAdmissibleSubcat`, `cosyzygySubcat`, `cosyzygySubcat_le_rightAdmissibleSubcat`, `rightHomFunctorK`, `rightHomFunctorG` | Repaired `IsCoexactOn S V ∧ IsExactOn S V` (`rightAdmissible_v_coexact_only_counterexample`) |
| Lemma 4.1 (lines 717–753) | `rightHomFunctorK_exact`, `isFinitelyPresented_rightHomFunctorK_obj` | Faithful |
| Theorem 4.2 (lines 757–864) | `isEquivalence_rightHomFunctorG` | Faithful on repaired `X^R_V` |
| Section 4 Cosyzygy Corollary 4.3 (lines 866–881) | `cosyzygySubcat_eq_setOf_hom_zero` | Repaired retract closure (`cosyzygy_corollary_requires_retract_closure`) |
| Section 4 Injective Specialization Corollary 4.4 (`[ZZ1, Theorem 3.13]`, lines 886–889) | `rightAdmissibleSubcat_injectiveSubcat_iff`, `isEquivalence_rightHomFunctorG_injectiveSubcat` | Faithful |

## Formalization Notes

Four statement discrepancies in `main.tex` are formally repaired below, each accompanied by a
standard-Lean-axiom counterexample. Two additional modeling notes apply across the formalization:

- **Exactness / coexactness convention in `Defs.lean`**: In `Defs.lean`, `IsExactOn` and
  `IsCoexactOn` (as well as `IsProjective` and `IsInjective`) formulate exactness of induced Hom
  sequences via surjectivity of morphism extension/lifting, dropping the exact-category `0 →`
  monicity condition written in `main.tex:303, 317`. This coincides with the manuscript's
  definitions in exact and abelian categories, matches every proof step in `main.tex`, and
  strengthens the downstream equivalences (Theorems 3.3, 4.2, and 1.1) on general extriangulated
  categories (`ExtriangulatedStructure`).
- **Standing projective/injective hypotheses**: The source's standing assumption that `C` has
  enough projective objects is not needed for Theorem 1.1(1)–(2) (only enough injective objects are
  used in Theorem 3.3 / Theorem 1.1(1)), and all standing hypotheses hold jointly on non-degenerate
  `RepA3` examples (`Papers.arxiv_2408_14098.standing_hypotheses_nonvacuous`).

All four items below concern compiled statements in `main.tex`
(`arXiv:2408.14098v1`). Each discrepancy admits a clean repair under which the intended proofs and
downstream claims go through in full, and each un-repaired literal statement is refuted under all
standing hypotheses by a formal counterexample proved under standard Lean axioms.

Joint satisfiability of all standing and section hypotheses on a non-degenerate category is
simultaneously verified by `Papers.arxiv_2408_14098.standing_hypotheses_nonvacuous` (using the
representation category `RepA3 := Fin 3 ⥤ FGModuleRepr.{0} ℚ`).

---

### 1. Remark 2.10 (`[ZZ1, Remark 2.9]`) Requires Closure Under Direct Summands (`Retracts`)

- **Source location**: `main.tex:394–405` (`Remark 2.10`, citing `[ZZ1, Remark 2.9]`).
- **Discrepancy**: Section 2 (`main.tex:369`) states as a standing convention that subcategories are
  full and closed under isomorphisms and finite direct sums, without explicitly requiring closure
  under direct summands (retracts). Under only those standing closures, if $\mathcal{X}$ is
  strongly contravariantly (resp. covariantly, functorially) finite in $\mathcal{C}$, every
  projective (resp. injective) object is a retract of an object of $\mathcal{X}$, which yields
  $\mathcal{P}(\mathcal{C}) \subseteq \mathcal{X}$ (resp. $\mathcal{I}(\mathcal{C}) \subseteq
  \mathcal{X}$) only when $\mathcal{X}$ is closed under retracts.
- **Counterexample (`Papers.arxiv_2408_14098.remark2_9_requires_retract_closure`)**: On the small
  semisimple abelian category `FinBoolProd := Discrete Bool ⥤ FGModuleRepr.{0} ℚ`, the
  subcategory $\mathcal{X} = \{ M \mid \dim_{\mathbb{Q}} M_0 = \dim_{\mathbb{Q}} M_1 \}$ contains
  zero, is closed under isomorphisms and binary biproducts, and is strongly functorially finite in
  $\mathcal{C}$ (using diagonal approximations $M_0 \oplus M_1$ at both vertices), yet contains
  neither all projectives nor all injectives (e.g. $(\mathbb{Q}, 0)$).
- **Repair**: `isStronglyContravariantlyFinite_iff`, `isStronglyCovariantlyFinite_iff`, and
  `isStronglyFunctoriallyFinite_iff` in [Defs.lean](Papers/arxiv_2408_14098/Defs.lean) take `[X.IsStableUnderRetracts]`.

---

### 2. Section 4 Cosyzygy Characterization Requires Retract Closure of $\Omega^{-1}_{\mathcal{V}}\mathcal{X}$

- **Source location**: `main.tex:866–881` (unlabelled corollary to Theorem 4.2).
- **Discrepancy**: The proof (`main.tex:879–880`) deduces $A \in \Omega^{-1}_{\mathcal{V}}\mathcal{X}$
  from $[1_A] = 0$ in $\mathcal{X}^R_{\mathcal{V}} / [\Omega^{-1}_{\mathcal{V}}\mathcal{X}]$.
  Since $1_A \in [\Omega^{-1}_{\mathcal{V}}\mathcal{X}]$ means $A$ is a direct summand (retract) of
  an object in $\Omega^{-1}_{\mathcal{V}}\mathcal{X}$, the reverse inclusion
  $\{ A \in \mathcal{X}^R_{\mathcal{V}} \mid \mathrm{Hom}_{\mathcal{C}/[\mathcal{V}]}(\mathcal{X}, A) = 0 \}
  \subseteq \Omega^{-1}_{\mathcal{V}}\mathcal{X}$ requires $\Omega^{-1}_{\mathcal{V}}\mathcal{X}$ to
  be closed under retracts.
- **Counterexample (`Papers.arxiv_2408_14098.cosyzygy_corollary_requires_retract_closure`)**: On
  `FinBoolProd` with $\mathcal{X} = \{ M \mid \dim M_0 \le \dim M_1 \}$ and
  $\mathcal{V} = \{ M \mid \dim M_0 = \dim M_1 \}$ (where all standing and Section 4 hypotheses
  hold), the object $A = (0, \mathbb{Q})$ lies in $\mathcal{X}^R_{\mathcal{V}}$ (satisfying both
  $\mathcal{V}$-exactness and $\mathcal{V}$-coexactness) and satisfies
  $\mathrm{Hom}_{\mathcal{C}/[\mathcal{V}]}(\mathcal{X}, A) = 0$, yet does not lie in the
  un-retract-closed subcategory `literalCosyzygySubcat`.
- **Repair**: `cosyzygySubcat_eq_setOf_hom_zero` in [RightQuotientEquiv.lean](Papers/arxiv_2408_14098/RightQuotientEquiv.lean)
  assumes `[(cosyzygySubcat S V X).IsStableUnderRetracts]`.

---

### 3. Section 3 $\mathcal{X}^{\mathcal{U}}_L$ Uses $\mathcal{U}$-Coexactness (`IsCoexactOn`) Rather Than $\mathcal{U}$-Exactness (`IsExactOn`)

- **Source location**: `main.tex:494–497, 514, 526, 547, 591, 132`.
- **Discrepancy**: In Section 3 (`main.tex:496, 514`), the text describes $\mathcal{X}^{\mathcal{U}}_L$
  using "`$\mathcal{U}$-exact`" $\mathbb{E}$-triangles $A \to X_0 \to X_1$. However, in the
  contravariant functor $\mathbb{H}(A) = \mathbb{E}(-, A)|_{\mathcal{X}}$ on
  $\underline{\mathcal{X}} = \mathcal{X} / [\mathcal{U}]$, morphisms factoring through $\mathcal{U}$
  must annihilate $\mathbb{E}(-, A)$ (i.e. $\mathbb{E}(\mathcal{U}, A) = 0$), and the manuscript's
  own proofs at `main.tex:526` (Lemma 3.2) and `main.tex:591` (Theorem 3.3(2)) explicitly lift
  morphisms $U \to X_1$ along $X_0 \to X_1$ for $U \in \mathcal{U}$, which is the definition of
  $\mathcal{U}$-coexactness (`IsCoexactOn S U`).
- **Counterexample (`Papers.arxiv_2408_14098.leftAdmissible_u_exact_counterexample`)**: On
  `RepA3 := Fin 3 ⥤ FGModuleRepr.{0} ℚ` (the linear quiver $0 \to 1 \to 2$), taking
  $\mathcal{X} = \mathcal{I}(\mathcal{C})$ and $\mathcal{U} = \{ W \in \mathcal{I}(\mathcal{C}) \mid W_0 \to W_1 \text{ injective} \}$,
  all standing and Section 3 hypotheses hold, the simple injective-resoluble object $S_2$ admits a
  $\mathcal{U}$-exact short exact sequence $0 \to S_2 \to I_2 \to I_1 \to 0$ with
  $I_1 \in \mathcal{U}$, yet $\mathrm{Ext}^1(I_1, S_2) \neq 0$ while $1_{I_1} = 0$ in
  $\mathcal{X} / [\mathcal{U}]$. Hence $\mathbb{E}(-, S_2)|_{\mathcal{X}}$ cannot descend to any
  functor on $\mathcal{X} / [\mathcal{U}]$, refuting the literal "`$\mathcal{U}$-exact`" versions
  of Lemma 3.2, Theorem 3.3, and Theorem 1.1(1).
- **Repair**: `leftAdmissibleSubcat` in [LeftQuotientBasic.lean](Papers/arxiv_2408_14098/LeftQuotientBasic.lean) is defined
  with `IsCoexactOn S U`, under which Lemma 3.2, Theorem 3.3, Corollary 3.4, the cluster-tilting and
  abelianness corollaries, and Theorem 1.1(1) are proved in full.

---

### 4. Section 4 $\mathcal{X}^R_{\mathcal{V}}$ Also Uses $\mathcal{V}$-Exactness (`IsExactOn`)

- **Source location**: `main.tex:682–683, 802–805, 855–856, 886–889, 134`.
- **Discrepancy**: The definition of $\mathcal{X}^R_{\mathcal{V}}$ at `main.tex:682–683` writes only
  "`$\mathcal{V}$-coexact`" for $X_1 \to X_0 \to A$, whereas the proof of Theorem 4.2(2)
  (`main.tex:802–805`) extends $X_1 \to V$ along $X_1 \to X_0$ and the proof of Theorem 4.2(3)
  (`main.tex:855–856`) likewise uses that $X_1 \to X_0 \to A$ is $\mathcal{V}$-exact (`IsExactOn S V`).
- **Counterexample (`Papers.arxiv_2408_14098.rightAdmissible_v_coexact_only_counterexample`)**: On
  `RepA3`, taking $\mathcal{X} = \mathcal{P}(\mathcal{C})$ and
  $\mathcal{V} = \{ W \in \mathcal{P}(\mathcal{C}) \mid W_1 \to W_2 \text{ surjective} \}$, all
  standing and Section 4 hypotheses hold, and the simple object $S_0$ admits a $\mathcal{V}$-coexact
  (but not $\mathcal{V}$-exact) short exact sequence $0 \to P_1 \to P_0 \to S_0 \to 0$ with
  $P_1, P_0 \in \mathcal{X}$. Then $\mathrm{Hom}_{\mathcal{C}/[\mathcal{V}]}(\mathcal{X}, S_0) = 0$
  (so $\mathbb{G}(1_{S_0}) = 0$), yet $S_0$ is not a retract of any object in
  $\Omega^{-1}_{\mathcal{V}}\mathcal{X}$, so $1_{S_0} \neq 0$ in
  $\mathcal{X}^R_{\mathcal{V}} / [\Omega^{-1}_{\mathcal{V}}\mathcal{X}]$ and $\mathbb{G}$ fails
  to be faithful under the $\mathcal{V}$-coexact-only definition.
- **Repair**: `rightAdmissibleSubcat` in [RightQuotientBasic.lean](Papers/arxiv_2408_14098/RightQuotientBasic.lean) requires
  both `IsCoexactOn S V` and `IsExactOn S V` (which holds automatically in the classical case
  $\mathcal{V} = \mathcal{I}(\mathcal{C})$, as proved in `rightAdmissibleSubcat_injectiveSubcat_iff`
  in [RightQuotientEquiv.lean](Papers/arxiv_2408_14098/RightQuotientEquiv.lean)), making Theorem 4.2, Theorem 1.1(2), and
  both Section 4 corollaries hold in full.
