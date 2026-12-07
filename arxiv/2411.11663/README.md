# Clifford algebras and Littlewood-Richardson coefficients (`arXiv:2411.11663v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Clifford algebras and Littlewood-Richardson coefficients*
- **Author(s)**: Kieran Calvert, Karmen Grizelj, Andrey Krutov, Pavle Pandžić
- **Copyright**: Copyright © 2024 Kieran Calvert, Karmen Grizelj, Andrey Krutov, Pavle Pandžić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.11663 (`arXiv:2411.11663v1`); arXiv math.RT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview and Formalization Scope

This directory contains a Lean 4 formalization of the Grassmannian and general equal-rank
symmetric pair results from the compiled LaTeX source (`main.tex`, `arXiv:2411.11663v1`), proved
entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry` placeholders and zero external theorem axioms.

Specifically:
- **Section 1 & Section 3 (Grassmannian symmetric pair `(𝔤𝔩_n(ℂ), 𝔤𝔩_k(ℂ) ⊕ 𝔤𝔩_{n-k}(ℂ))`)**:
  every compiled definition, construction, theorem (Theorem 1.4 and Theorem 1.5), box-choice
  corollary, Algorithm 1, `GL_m(ℂ)` Hom-multiplicity statement, and worked example (Examples 3.1
  and 3.2) is formalized.
- **Section 2 (General equal-rank compact/reductive symmetric pairs & Remark 2.4)**: Lemmas 2.2
  and 2.3 are proved at full finite reflection-group generality (`WeylOrbitEval.lean`), and the
  Section 2 equal-rank symmetric-pair structure theory (`main.tex:673–756`) and Theorem 1.4 are
  formalized both for the Grassmannian pair (`CliffordCohomology.lean`, including the bidirectional
  filtration equivalence `structureAlgEquiv_mem_filtration_two_mul_iff`) and for an arbitrary
  connected equal-rank compact/reductive symmetric pair `(𝔤, 𝔨)` (`EqualRankSpin.lean`–`EqualRankStructure.lean`,
  including `ofCompactRealForm`, Kostant's multiplicity-free spin decomposition
  `isInternal_spinComponent`, the reductive Harish-Chandra isomorphism `equalRankHarishChandra`,
  the central `tikzcd` square, `equalRankStructureAlgEquiv`, forward degree-doubling filtration
  inclusion, odd-step stabilization `Cl^{≤ 2d+1}(𝔭)^𝔨 ≤ Cl^{≤ 2d}(𝔭)`, `gr(I_ρ) = I_+`,
  `compactRealFormStructureAlgEquiv`, and the `(SU(2), U(1))` witness `suTwoStructureAlgEquiv`).
  For the unlabeled Remark 2.4 (`main.tex:758–761`), `disjointOrbitEval_surjective` formalizes
  polynomial Weyl-orbit surjectivity onto `Pr(S)` for disjoint `W_𝔨`-orbits without
  trivial-stabilizer assumptions (the Lie-algebraic unequal-rank `α : U(𝔨)^𝔨 → Pr(S) ⊊ Cl(𝔭)^𝔨`
  and `[CGKP]` kernel statements cited in prose are not separately formalized).

All paper-specific declarations live inside `namespace Papers.arxiv_2411_11663` and are built on
canonical shared types from `Mathlib`, `TauCeti`, and `PaperLib` (symmetric algebras,
multivariate Schur polynomials, Young diagrams and Littlewood–Richardson tableaux, Weyl modules,
PBW-filtered universal enveloping algebras, Lie-algebraic symmetric pairs, Clifford/exterior algebras,
Schubert rings of Grassmannians, and compact homogeneous spaces). Minor, repairable typographic and
convention discrepancies found in the source preprint are documented with compiling Lean 4
counterexample witnesses and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

The formalization comprises the following Lean 4 modules under `Papers/arxiv_2411_11663/`:

| Module | Mathematical Role |
| :--- | :--- |
| [`WeylOrbitEval.lean`](Papers/arxiv_2411_11663/WeylOrbitEval.lean) | Finite reflection-group orbit evaluation `ev_ρ`, `W_𝔨`-summed Lagrange interpolation (Lemma 2.2), codimension of `I_ρ` and `I_+` (Lemma 2.3), kernel isomorphism, and `gr(I_ρ) = I_+`. |
| [`EqualRankSpin.lean`](Papers/arxiv_2411_11663/EqualRankSpin.lean) | Arbitrary equal-rank complex reductive symmetric pairs `EqualRankSymmetricPair 𝔤`, compact real form constructor `ofCompactRealForm`, root-space partition `Δ = Δ_𝔨 ⊔ Δ_𝔭`, and reductivity of `𝔨`. |
| [`EqualRankWeyl.lean`](Papers/arxiv_2411_11663/EqualRankWeyl.lean) | Compatible bases `(b_𝔤, b_𝔨)`, Weyl group embedding `W_𝔨 →* W_𝔤`, Kostant's coset transversal `W^1`, pseudoreflection representation on `𝔱`, and regularity of `ρ`. |
| [`EqualRankSpinDecomp.lean`](Papers/arxiv_2411_11663/EqualRankSpinDecomp.lean) | Fock spin module `S = ⋀ 𝔭⁻`, `Cl(𝔭) ≃ₐ[ℂ] End_ℂ(S)`, `α : U(𝔨) →ₐ[ℂ] Cl(𝔭)`, grading element `t_θ`, and highest-weight vectors `v_σ` (`σ ∈ W^1`). |
| [`EqualRankSpinKostant.lean`](Papers/arxiv_2411_11663/EqualRankSpinKostant.lean) | Irreducibility and pairwise inequivalence of `E_{σρ - ρ_𝔨}`, Kostant's character identity, and multiplicity-free decomposition `S = ⨁_{σ ∈ W^1} E_{σρ - ρ_𝔨}`. |
| [`EqualRankHarishChandra.lean`](Papers/arxiv_2411_11663/EqualRankHarishChandra.lean) | Schur isomorphism `Cl(𝔭)^𝔨 ≃ₐ[ℂ] End_𝔨(S) ≃ₐ[ℂ] (W^1 → ℂ)` and filtered reductive Harish-Chandra isomorphism `equalRankHarishChandra : Z(U(𝔨)) ≃ₐ[ℂ] S(𝔱)^{W_𝔨}`. |
| [`EqualRankStructure.lean`](Papers/arxiv_2411_11663/EqualRankStructure.lean) | General equal-rank central `tikzcd` square, Theorem 1.4 (`equalRankStructureAlgEquiv`, `compactRealFormStructureAlgEquiv`), forward degree-doubling, odd-step stabilization, and `(SU(2), U(1))` witness `suTwoStructureAlgEquiv`. |
| [`TypeAShuffles.lean`](Papers/arxiv_2411_11663/TypeAShuffles.lean) | `(S_{k+m}, S_k × S_m)` shuffle combinatorics `W^1`, Weyl vector `ρ`, regularity, coset factorization, and the Maya/box bijection `BoxDiagram k m ≃ W^1`. |
| [`TypeASchubertBridge.lean`](Papers/arxiv_2411_11663/TypeASchubertBridge.lean) | Type A invariants `weylInvariants`, Borel presentation `weylInvariants ⧸ I_+ ≃ₐ SchubertRing`, `boxSchurSubspace` (`𝒫_{k×m}`), `typeAOrbitEval`, and invertibility of `schurEvalMatrix`. |
| [`HarishChandraTriangular.lean`](Papers/arxiv_2411_11663/HarishChandraTriangular.lean) | Triangular PBW Cartan projection, affine root-shift automorphism, `glHCMap`, filtration bounds, and highest-weight evaluation for `𝔤𝔩_m(ℂ)`. |
| [`HarishChandraGl.lean`](Papers/arxiv_2411_11663/HarishChandraGl.lean) | Filtered Harish-Chandra algebra isomorphism `glHarishChandra : Z(U(𝔤𝔩_m(ℂ))) ≃ₐ[ℂ] ℂ[x_1,...,x_m]^{S_m}` with strict PBW degree compatibility and infinitesimal characters. |
| [`HarishChandra.lean`](Papers/arxiv_2411_11663/HarishChandra.lean) | Product extension `prodGlHarishChandra` for `𝔤𝔩_k(ℂ) × 𝔤𝔩_m(ℂ)` with strict PBW filtration compatibility and simultaneous highest-weight evaluation. |
| [`SpinModule.lean`](Papers/arxiv_2411_11663/SpinModule.lean) | Grassmannian symmetric pair `(𝔤𝔩_n(ℂ), 𝔤𝔩_k(ℂ) ⊕ 𝔤𝔩_{n-k}(ℂ))`, trace quadratic form `Q_𝔭`, spin module `S = ⋀ 𝔭⁺`, `α : U(𝔨) → Cl(𝔭)` `(1.2)`, and `Cl(𝔭)^𝔨 ≃ₐ[ℂ] End_𝔨(S)`. |
| [`SpinHighestWeight.lean`](Papers/arxiv_2411_11663/SpinHighestWeight.lean) | Explicit bivector/creation-annihilation formulas on `S`, exterior-power `𝔨`-stability, and right-justified Young-diagram highest-weight vectors `v_λ`. |
| [`SpinComponents.lean`](Papers/arxiv_2411_11663/SpinComponents.lean) | Irreducibility of cyclic spin summands `E_{σ_λ ρ - ρ_k}`, pairwise non-isomorphism across distinct `λ`, and product Weyl-dimension formula. |
| [`SpinDecomposition.lean`](Papers/arxiv_2411_11663/SpinDecomposition.lean) | Dual Cauchy identity for `k × (n-k)` diagrams, multiplicity-free decomposition `S = ⨁_λ E_λ`, orthogonal projections `π_λ`, and `Cl(𝔭)^𝔨 ≃ₐ[ℂ] (BoxDiagram k (n - k) → ℂ)`. |
| [`CliffordCohomology.lean`](Papers/arxiv_2411_11663/CliffordCohomology.lean) | Compact homogeneous Grassmannian `U(n)/(U(k)×U(n-k)) ≃ₜ Gr(k, ℂ^n)`, central `tikzcd` square, Lemma 2.2 witness, unlabeled Remark 2.4 (`disjointOrbitEval_surjective`), and Grassmannian Theorem 1.4 (`structureAlgEquiv`). |
| [`CartanBorelExterior.lean`](Papers/arxiv_2411_11663/CartanBorelExterior.lean) | Lie derivations on `⋀ 𝔭` and `⋀ 𝔭^*`, Chevalley `equivExterior` intertwining, Cartan–Borel isomorphism `(1.1)` via `gr α`, and top-degree wedge product `grAlphaSchur_mul`. |
| [`Examples.lean`](Papers/arxiv_2411_11663/Examples.lean) | Two-row Schur evaluation formulas, general matrix-Hadamard bridge, worked `2 × 2` Example 3.1 (`15` bullet products), and `s_{(1,1)}` / `M` / `M⁻¹` discrepancy proofs. |
| [`Example32.lean`](Papers/arxiv_2411_11663/Example32.lean) | Worked `2 × 3` Example 3.2 (`10 × 10` inverse pair, all `45` bullet products, `10×10×10` LR recovery) and `𝔤𝔩_3 ⊕ 𝔤𝔩_2` discrepancy counterexamples. |
| [`LittlewoodRichardson.lean`](Papers/arxiv_2411_11663/LittlewoodRichardson.lean) | Theorem 1.5, box-choice corollaries, repaired Algorithm 1 + counterexamples, `(n=4, k=2)` non-vacuity, and `GL_m(ℂ)` Hom-multiplicity. |

## Source-to-Lean Correspondence

All line numbers refer to `main.tex` (`arXiv:2411.11663v1`):

- **Section 1 — Introduction (`main.tex:545–672`)**:
  - Compact symmetric space `U(n)/(U(k) × U(n - k)) ≅ Gr(k, ℂ^n)` (`main.tex:547–548`):
    `grassmannCompactQuotientHomeomorph`, `grassmannStabilizerMulEquiv`, `grassmannStabilizerHomeomorph`
    (`CliffordCohomology.lean`).
  - Cartan–Borel isomorphism `(1.1)` (`main.tex:549–556, 574–580, 602–604`):
    `typeAPositiveQuotientEquivSchubert` (`TypeASchubertBridge.lean`),
    `cartanBorelAlgEquiv`, `cartanBorelDualAlgEquiv`, `schubertRingEquivExteriorInvariants`
    (`CartanBorelExterior.lean`).
  - Tensor-product multiplicity `\dim \Hom_{\mathrm{GL}_m(\mathbb{C})}(V_\nu, V_\lambda \otimes V_\mu) = c^\nu_{\lambda\mu}` (`main.tex:563–566`):
    `finrank_intertwiningMap_weylRepOfShape_tprod` (`LittlewoodRichardson.lean`).
  - Grassmannian symmetric pair, `\alpha : U(\mathfrak{k}) \to \mathrm{Cl}(\mathfrak{p})` `(1.2)`, `W^1` `(1.3)`, spin module `S`, and
    `\mathrm{Cl}(\mathfrak{p})^{\mathfrak{k}} \cong \mathrm{End}_{\mathfrak{k}}(S) = \mathrm{Pr}(S)` (`main.tex:574–593`):
    `grassmannInvolution`, `isSymmetricDecomposition_grassmann`, `alphaLie`, `alphaAlg`,
    `alphaLie_eq_quarter_sum_mul_dualBasis`, `cliffordEquivEndSpin`, `cliffordInvariantsEquivEnd`
    (`SpinModule.lean`), `isInternal_spinComponent`, `endSpinEquivPi`, `cliffordInvariantsEquivPi`
    (`SpinDecomposition.lean`).
  - **Theorem 1.4 (`main.tex:594–600`)**:
    - *General equal-rank symmetric pairs*: `EqualRankSymmetricPair.equalRankStructureAlgEquiv`,
      `EqualRankSymmetricPair.equalRankStructureAlgEquiv_mk`,
      `EqualRankSymmetricPair.equalRankAlphaWeylHom_mem_filtration_two_mul`,
      `EqualRankSymmetricPair.equalRankCliffordInvariants_inf_filtration_two_mul_add_one`,
      `EqualRankSymmetricPair.compactRealFormStructureAlgEquiv`, and the `(SU(2), U(1))` witness
      `EqualRankSymmetricPair.suTwoStructureAlgEquiv` (`EqualRankStructure.lean`).
    - *Grassmannian pair*: `structureAlgEquiv`, `structureAlgEquiv_mk`,
      `structureAlgEquiv_mem_filtration_two_mul_iff`,
      `mem_filtration_two_mul_iff_alphaSchurBasis_repr`,
      `finrank_cliffordInvariants_inf_filtration_two_mul`,
      `cliffordInvariants_inf_filtration_two_mul_add_one` (`CliffordCohomology.lean`).
  - **Theorem 1.5 (`main.tex:608–620`)**:
    `theorem_main_hadamard_exteriorInvariants`, `theorem_main_hadamard_exteriorDualInvariants`,
    `theorem_main_boxSchurSubspace_hadamard`, `theorem_main_schubertRing_hadamard`,
    `theorem_main_matrix_equation` (`LittlewoodRichardson.lean`); `n × (n - k)` vs. `k × (n - k)`
    discrepancy documented in `thmMain_box_dimension_erratum` and [Formalization Notes](#formalization-notes).
  - **Box-choice corollaries (`main.tex:628–631`)**:
    `fitsInBox_of_card_le`, `lrCoeff_recovered_at_double_degree_box` (for arbitrary `λ, μ, ν` via
    `n = 2(|λ| + |μ|)`, `k = |λ| + |μ|`), `lrCoeff_recovered_in_containing_box` (`LittlewoodRichardson.lean`).
  - **Algorithm 1 (`main.tex:635–665`)**:
    `algorithm1Repaired`, `algorithm1Repaired_eq_lrCoeff` (`LittlewoodRichardson.lean`); source `ρ`
    duplication/shift and transpose convention discrepancies witnessed by
    `alg1_source_rho_length_and_noninjective` and `alg1_untransposed_mulVec_counterexample_ex31`.

- **Section 2 — Description of `\mathrm{Cl}(\mathfrak{p})^{\mathfrak{k}}` (`main.tex:673–773`)**:
  - Equal-rank compact/reductive symmetric pair setup, compatible bases, Weyl embedding, and `W^1` (`main.tex:673–677`):
    `EqualRankSymmetricPair`, `EqualRankSymmetricPair.ofCompactRealForm` (`EqualRankSpin.lean`),
    `EqualRankSymmetricPair.b𝔤`, `EqualRankSymmetricPair.b𝔨`, `EqualRankSymmetricPair.weylEmbed`,
    `EqualRankSymmetricPair.W1`, `EqualRankSymmetricPair.existsUnique_mul_mem_W1` (`EqualRankWeyl.lean`).
  - Spin decomposition & filtration correspondence (`main.tex:677–695`):
    - *General equal-rank pairs*: `EqualRankSymmetricPair.SpinModule`,
      `EqualRankSymmetricPair.cliffordEquivEndSpin`, `EqualRankSymmetricPair.alphaAlg`,
      `EqualRankSymmetricPair.spinHighestWeightVector` (`EqualRankSpinDecomp.lean`),
      `EqualRankSymmetricPair.isIrreducible_spinComponent`,
      `EqualRankSymmetricPair.isEmpty_lieModuleEquiv_spinComponent_of_ne`,
      `EqualRankSymmetricPair.isInternal_spinComponent` (`EqualRankSpinKostant.lean`),
      `EqualRankSymmetricPair.equalRankCliffordInvariantsEquivPi`,
      `EqualRankSymmetricPair.equalRankHarishChandra` (`EqualRankHarishChandra.lean`), and
      `EqualRankSymmetricPair.equalRankCliffordInvariants_inf_filtration_two_mul_add_one`
      (`EqualRankStructure.lean`).
    - *Grassmannian pair*: `spinHighestWeightVector`, `spinRowWeight`, `spinColWeight`
      (`SpinHighestWeight.lean`), `isIrreducible_spinComponent`, `finrank_spinComponent`
      (`SpinComponents.lean`), `isInternal_spinComponent`, `isInternal_spinComponent_exteriorPower`
      (`SpinDecomposition.lean`), and `structureAlgEquiv_mem_filtration_two_mul_iff`
      (`CliffordCohomology.lean`).
  - Evaluation map `\mathrm{ev}_\rho` `(2.1)`, ideals `I_\rho`, `I_+`, and commutative `tikzcd` square (`main.tex:696–702, 750–756`):
    `orbitEval`, `shiftedWeylIdeal`, `positiveWeylIdeal` (`WeylOrbitEval.lean`),
    `EqualRankSymmetricPair.equalRankAlphaCenterHom`,
    `EqualRankSymmetricPair.equalRankCliffordInvariantsEquivPi_equalRankAlphaCenterHom` (`EqualRankStructure.lean`),
    `typeAOrbitEval`, `typeAShiftedIdeal`, `typeAPositiveIdeal` (`TypeASchubertBridge.lean`),
    `leviHarishChandra`, `alphaCenterHom`, `cliffordInvariantsEquivShufflePi_alphaCenterHom`
    (`CliffordCohomology.lean`).
  - **Lemma 2.2 (`main.tex:703–728`)**:
    `orbitEval_surjective` (`WeylOrbitEval.lean`), `EqualRankSymmetricPair.equalRankOrbitEval_surjective`,
    `EqualRankSymmetricPair.equalRankAlphaCenterHom_surjective` (`EqualRankStructure.lean`),
    `typeAOrbitEval_surjective` (`TypeASchubertBridge.lean`), `alphaCenterHom_surjective`
    (`CliffordCohomology.lean`); `1 / |W_{\mathfrak{k}}|` proof-normalization note witnessed by
    `lemma22_normalized_interpolator_ne_one_four_two`.
  - **Lemma 2.3 (`main.tex:734–745`)**:
    `finrank_quotient_shiftedWeylIdeal`, `finrank_quotient_positiveWeylIdeal`,
    `ker_orbitEval_eq_shiftedWeylIdeal`, `orbitEvalQuotientAlgEquiv` (`WeylOrbitEval.lean`),
    `EqualRankSymmetricPair.finrank_quotient_equalRankShiftedWeylIdeal`,
    `EqualRankSymmetricPair.ker_equalRankOrbitEval_eq_shiftedWeylIdeal`,
    `EqualRankSymmetricPair.equalRankOrbitEvalQuotientAlgEquiv` (`EqualRankStructure.lean`),
    `finrank_quotient_typeAShiftedIdeal`, `typeAShiftedQuotientAlgEquiv` (`TypeASchubertBridge.lean`).
  - **Remark 2.4 (unlabeled, `main.tex:758–761`)**:
    `disjointOrbitEval`, `disjointOrbitEval_surjective` (`CliffordCohomology.lean`, polynomial
    Weyl-orbit surjectivity onto `Pr(S)` for disjoint `W_{\mathfrak{k}}`-orbits without
    trivial-stabilizer assumptions).
  - **Proof of Theorem 1.5 (`main.tex:763–773`)**:
    `extComp_mul_extComp_eq_extComp_equivExterior`, `grAlphaSchur_wedge_eq_cliffordMul_extComp`,
    `grAlphaSchur_mul` (`CartanBorelExterior.lean`) combined with `hadamard_degProj_eq_lrCoeff`
    (`LittlewoodRichardson.lean`).

- **Section 3 — Examples (`main.tex:779–929`)**:
  - **Example 3.1 (`\mathfrak{gl}_4`, `\mathfrak{gl}_2 \oplus \mathfrak{gl}_2`, `2 × 2` box, `main.tex:783–839`)**:
    `ex31OrbitPoints_eq`, `ex31SchurEval_eq`, `ex31M`, `ex31MInv`, `ex31M_mul_ex31MInv`, all `15`
    deformed bullet products (`ex31_bullet_10_10`–`ex31_bullet_22_22`), and `ex31Bullet_degProj_eq_lrCoeff`
    (`Examples.lean`), together with `nonvacuity_four_two` (`LittlewoodRichardson.lean`) and witnesses
    `ex31_s11_missing_comma_discrepancy`, `ex31MDisplayed_eq_submatrix`,
    `ex31MInvDisplayed_comparison`, `ex31MInvDisplayed_row2_not_inv`.
  - **Example 3.2 (`\mathfrak{gl}_5`, `\mathfrak{gl}_2 \oplus \mathfrak{gl}_3`, `2 × 3` box, `main.tex:841–929`)**:
    `ex32OrbitPoints_eq`, `ex32SchurEval_eq`, `ex32M`, `ex32MInv`, `ex32M_mul_ex32MInv`, all `45`
    deformed bullet products (`ex32_bullet_10_10`–`ex32_bullet_33_33`), and `ex32Bullet_degProj_eq_lrCoeff`
    (`Example32.lean`), plus discrepancy witnesses `ex32_gl3_gl2_rowLen_not_fitsInBox` and
    `ex32_gl3_gl2_no_eval_neg64`.

## Verification

To verify the full formalization on a clean workspace:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2411_11663'
lake exe axioms --module 'Papers.arxiv_2411_11663'
```

## Formalization Notes

This document records minor, repairable discrepancies observed between the compiled LaTeX source of
Kieran Calvert, Karmen Grizelj, Andrey Krutov, and Pavle Pandžić, *"Clifford algebras and
Littlewood-Richardson coefficients"* (`main.tex`, `arXiv:2411.11663v1`),
and the faithful formalization in `Papers/arxiv_2411_11663/`. Every item below is accompanied by a
compiling Lean 4 counterexample/comparison theorem (proved under standard Lean axioms inside
`namespace Papers.arxiv_2411_11663`) and a verified sharp repair used for all downstream results.

### 1. Theorem 1.5 (`main.tex:616`): `n × (n - k)` vs. `k × (n - k)` Box Index

- **Source statement (`main.tex:616`, `arXiv:2411.11663v1`)**:
  The linear isomorphism in Part 2 of Theorem 1.5 typesets the polynomial Schur subspace as
  `\mathcal{P}_{n \times (n - k)}`.
- **Discrepancy**: For `\mathfrak{g} = \mathfrak{gl}_n(\mathbb{C})` and
  `\mathfrak{k} = \mathfrak{gl}_k(\mathbb{C}) \oplus \mathfrak{gl}_{n-k}(\mathbb{C})`, the
  Schubert basis of `H^*(Gr(k, \mathbb{C}^n))` and the Schur basis `\{s_\lambda\}` matching
  `Cl(\mathfrak{p})^{\mathfrak{k}}` are indexed by partitions fitting inside the `k \times (n - k)`
  box (`\binom{n}{k}` partitions), not the `n \times (n - k)` box (`\binom{2n-k}{n}` partitions).
- **Formal witness**: `Papers.arxiv_2411_11663.thmMain_box_dimension_erratum`
  (`Papers/arxiv_2411_11663/LittlewoodRichardson.lean`) proves for `(n, k) = (4, 2)` that
  `Fintype.card (YoungDiagram.BoxDiagram 4 2) = 15`, whereas
  `Module.finrank ℂ (cliffordInvariants 4 2) = 6`.
- **Formalized repair**: Theorem 1.5 is formalized on `boxSchurSubspace ℂ k (n - k)` (`\mathcal{P}_{k \times (n - k)}`)
  in `Papers.arxiv_2411_11663.theorem_main_boxSchurSubspace_hadamard`,
  `Papers.arxiv_2411_11663.theorem_main_schubertRing_hadamard`, and
  `Papers.arxiv_2411_11663.theorem_main_matrix_equation`.

### 2. Algorithm 1 (`main.tex:643, 650, 653, 657`): Weyl Vector Length and Matrix Transpose Convention

- **Source statements (`main.tex:643, 650, 653, 657`, `arXiv:2411.11663v1`)**:
  1. Line `643` defines `\rho = \{\frac{n+1}{2}, \frac{n+1}{2} - 1, \dots, \frac{n+1}{2} - (n - 1),
     \frac{n+1}{2} - (n - 1)\}` (listing `n + 1` coordinates with a repeated trailing entry, and a
     `+1` shift relative to the traceless Weyl vector `\rho_j = \frac{n-1}{2} - j`).
  2. Line `650` defines `M[i, j] = \mathrm{Poly}[i](\mathrm{Pts}[j])` (rows indexed by partitions
     `\lambda_i`, columns indexed by shuffle orbit points `\sigma_j \rho`), while lines `653` and
     `657` form `X_\lambda = M \cdot E_\lambda`, `X_\mu = M \cdot E_\mu`, and `Z = M^{-1} \cdot W`
     (left matrix-vector multiplication) instead of `M^{\mathsf{T}} \cdot E_\lambda` and
     `(M^{\mathsf{T}})^{-1} \cdot W` (equivalently row-vector right multiplication
     `E_\lambda \cdot M` and `W \cdot M^{-1}`).
- **Discrepancy**:
  1. The literal list on line `643` has length `n + 1 \ne n` and is not coordinate-distinct for any
     `n \ge 1`.
  2. With `M[i, j] = s_{\lambda_i}(\sigma_j \rho)` (matching the explicit matrix `M` displayed later
     in Examples 3.1 and 3.2), the evaluation vector of `s_\lambda` across orbit points is the
     `i`-th *row* `E_\lambda \cdot M = M^{\mathsf{T}} \cdot E_\lambda`, not the column `M \cdot E_\lambda`.
     For instance, on `k = 2, m = 2`, multiplying literally on the left by `ex31M` and `ex31MInv`
     produces incorrect Littlewood–Richardson coefficients for `s_{(1,0)} \cdot s_{(1,0)}`.
- **Formal witnesses**:
  - `Papers.arxiv_2411_11663.alg1_source_rho_length_and_noninjective`
    (`Papers/arxiv_2411_11663/LittlewoodRichardson.lean`) proves for every `n \ge 1` that
    `(alg1SourceRhoList n).length = n + 1`, `(alg1SourceRhoList n).length \ne n`, and
    `\neg (alg1SourceRhoList n).Nodup`.
  - `Papers.arxiv_2411_11663.alg1_untransposed_mulVec_counterexample_ex31`
    (`Papers/arxiv_2411_11663/LittlewoodRichardson.lean`) proves that replacing row multiplication by
    left multiplication `ex31M *ᵥ E` and `ex31MInv *ᵥ W` disagrees with the `(2, 2)`
    Littlewood–Richardson coefficients of `s_{(1,0)} \cdot s_{(1,0)}`.
- **Formalized repair**: `Papers.arxiv_2411_11663.algorithm1Repaired` and
  `Papers.arxiv_2411_11663.algorithm1Repaired_eq_lrCoeff` use the `n`-coordinate Weyl vector
  `weylVector K (k + m)` and row-vector multiplication `E ᵥ* M` (equivalently `M^{\mathsf{T}} *ᵥ E`),
  recovering `Nat.card (TauCeti.LRTableau lam.1 ν.1 mu.1)` for all `k, m` and all partitions in the
  `k × m` box.

### 3. Lemma 2.2 Proof (`main.tex:725`): Normalization Factor `1 / |W_{\mathfrak{k}}|`

- **Source statement (`main.tex:725`, `arXiv:2411.11663v1`)**:
  Starting from an interpolator `Q_\sigma` with `Q_\sigma(\sigma\rho) = 1` and
  `Q_\sigma(w\tau\rho) = 0` for all `(w, \tau) \ne (\mathrm{id}, \sigma)`, the proof sets
  `P_\sigma = \frac{1}{|W_{\mathfrak{k}}|} \sum_{w \in W_{\mathfrak{k}}} w Q_\sigma` and
  writes `P_\sigma(\sigma\rho) = 1` and `P_\sigma(\tau\rho) = 0` for `\tau \ne \sigma`.
- **Discrepancy**: For `w \in W_{\mathfrak{k}}`, `(w Q_\sigma)(\sigma\rho) = Q_\sigma(w^{-1}\sigma\rho)`
  equals `1` when `w = \mathrm{id}` and `0` otherwise, so averaging by `1 / |W_{\mathfrak{k}}|`
  yields `P_\sigma(\sigma\rho) = 1 / |W_{\mathfrak{k}}|`, not `1`. Lemma 2.2 itself (surjectivity of
  `\mathrm{ev}_\rho`) remains completely valid because `1 / |W_{\mathfrak{k}}| \ne 0` in
  characteristic zero; omitting the `1 / |W_{\mathfrak{k}}|` factor yields the exact Kronecker delta
  basis `P_\sigma(\tau\rho) = \delta_{\sigma,\tau}`.
- **Formal witness**: `Papers.arxiv_2411_11663.lemma22_normalized_interpolator_ne_one_four_two`
  (`Papers/arxiv_2411_11663/CliffordCohomology.lean`) proves for `(n, k) = (4, 2)` (`|W_{\mathfrak{k}}| = 4`)
  that the `(1 / |W_{\mathfrak{k}}|)`-scaled sum evaluates at `\sigma` to `1 / 4 \ne 1`.
- **Formalized repair**: The unscaled `W_{\mathfrak{k}}`-sum `orbitLagrangeBasis` satisfies exact
  Kronecker delta evaluation (`orbitEval_orbitLagrangeBasis`), and Lemma 2.2 is proved in full in
  `Papers.arxiv_2411_11663.orbitEval_surjective` and
  `Papers.arxiv_2411_11663.typeAOrbitEval_surjective`.

### 4. Example 3.1 (`main.tex:798`): Missing Comma in `s_{(1,1)}`

- **Source statement (`main.tex:798`, `arXiv:2411.11663v1`)**:
  The evaluation vector for `s_{(1,1)}` is typeset as
  `(\tfrac{3}{4} - \tfrac{3}{4}, -\tfrac{9}{4}, -\tfrac{1}{4}, -\tfrac{3}{4}, \tfrac{3}{4})`.
- **Discrepancy**: A comma is missing between the first two entries `\tfrac{3}{4}` and `-\tfrac{3}{4}`,
  which literally parses as a 5-tuple beginning with `\tfrac{3}{4} - \tfrac{3}{4} = 0` instead of the
  6-tuple `(\tfrac{3}{4}, -\tfrac{3}{4}, -\tfrac{9}{4}, -\tfrac{1}{4}, -\tfrac{3}{4}, \tfrac{3}{4}) \in \mathbb{Q}^6`
  (as also confirmed by the third bullet product computation and dimension `6`).
- **Formal witness**: `Papers.arxiv_2411_11663.ex31_s11_missing_comma_discrepancy`
  (`Papers/arxiv_2411_11663/Examples.lean`) proves that `s_{(1,1)}` evaluates across the six
  `(2, 2)`-shuffles to `![3 / 4, -3 / 4, -9 / 4, -1 / 4, -3 / 4, 3 / 4]` and that its first entry
  `3 / 4` differs from `3 / 4 - 3 / 4 = 0`.

### 5. Example 3.1 (`main.tex:803–817`): Displayed `5 × 6` Matrices `M`, `M^{-1}` and Entry `(3, 1)` of `M^{-1}`

- **Source statement (`main.tex:803–817`, `arXiv:2411.11663v1`)**:
  The displayed matrices `M` and `M^{-1}` for `(\mathfrak{gl}_4, \mathfrak{gl}_2 \oplus \mathfrak{gl}_2)`
  each show `5` rows and `6` columns, and the `(3, 1)` entry (1-indexed row `3`, column `1`;
  0-indexed `(2, 0)`) of displayed `M^{-1}` is `\tfrac{1}{16}`.
- **Discrepancy**:
  1. Displayed `M` omits its 4th row `s_{(1,1)} = (\tfrac{3}{4}, -\tfrac{3}{4}, -\tfrac{9}{4}, -\tfrac{1}{4}, -\tfrac{3}{4}, \tfrac{3}{4})`.
  2. Displayed `M^{-1}` omits its 4th row `(\tfrac{81}{64}, 0, -\tfrac{9}{16}, \tfrac{9}{16}, 0, \tfrac{1}{4})`
     (dual to the 4th orbit point `(\tfrac{1}{2}, -\tfrac{1}{2}, \tfrac{3}{2}, -\tfrac{3}{2})`).
  3. The `(3, 1)` entry of `M^{-1}` is `\tfrac{1}{64}`, not `\tfrac{1}{16}` (using `\tfrac{1}{16}`
     prevents any `6 × 6` matrix containing that row from inverting `M`).
- **Formal witnesses** (`Papers/arxiv_2411_11663/Examples.lean`):
  - `Papers.arxiv_2411_11663.ex31MDisplayed_eq_submatrix` identifies the displayed `5 × 6` matrix
    `ex31MDisplayed` as `ex31M` with row index `3` deleted.
  - `Papers.arxiv_2411_11663.ex31MInvDisplayed_comparison` establishes exact agreement on rows
    `0, 1, 3, 4` of `ex31MInvDisplayed` with rows `0, 1, 4, 5` of `ex31MInv` and isolates the single
    entry difference `ex31MInvDisplayed 2 0 = 1 / 16` vs. `ex31MInv 2 0 = 1 / 64`.
  - `Papers.arxiv_2411_11663.ex31MInvDisplayed_row2_not_inv` proves that no `6 × 6` rational
    matrix `N` containing row `2` of `ex31MInvDisplayed` can satisfy `N * ex31M = 1` or
    `ex31M * N = 1`.
- **Formalized repair**: `Papers.arxiv_2411_11663.ex31M` and `Papers.arxiv_2411_11663.ex31MInv`
  are the complete `6 × 6` inverse pair (`ex31M_mul_ex31MInv`, `ex31MInv_mul_ex31M`), matching
  `(schurEvalMatrix ℚ 2 2 (weylVector ℚ 4))ᵀ` and all `15` bullet products in Example 3.1.

### 6. Example 3.2 (`main.tex:842, 880`): Levi Factor `\mathfrak{gl}_2 \oplus \mathfrak{gl}_3` vs. `\mathfrak{gl}_3 \oplus \mathfrak{gl}_2` and Underline Placement

- **Source statements (`main.tex:842, 880`, `arXiv:2411.11663v1`)**:
  1. Line `842` introduces Example 3.2 as `\mathfrak{g} = \mathfrak{gl}_5` and
     `\mathfrak{k} = \mathfrak{gl}_3 \oplus \mathfrak{gl}_2` (`k = 3, m = 2`).
  2. Line `880` displays `s_{(1,0)} \bullet s_{(3,0)} = s_{(3,1)} - \underline{4 s_{(0,0)} + 5 s_{(2,0)}}`.
- **Discrepancy**:
  1. The `10` basis partitions `(0,0), (1,0), (2,0), (1,1), (3,0), (2,1), (3,1), (2,2), (3,2), (3,3)`,
     the Schur evaluation matrix `M` (including the bottom-left entry `s_{(3,3)}(2, -2) = -64`),
     its inverse `M^{-1}`, and all `45` bullet products belong to `\mathfrak{k} = \mathfrak{gl}_2 \oplus \mathfrak{gl}_3`
     (`k = 2, m = 3`, two-variable Schur polynomials in the `2 × 3` box), not
     `\mathfrak{gl}_3 \oplus \mathfrak{gl}_2` (`3 × 2` box).
  2. On line `880`, placing the underline under `4 s_{(0,0)} + 5 s_{(2,0)}` after the minus sign
     visually suggests `-(4 s_{(0,0)} + 5 s_{(2,0)})`; the actual lower-degree part is
     `-4 s_{(0,0)} + 5 s_{(2,0)}` (so `s_{(1,0)} \bullet s_{(3,0)} = s_{(3,1)} - 4 s_{(0,0)} + 5 s_{(2,0)}`).
- **Formal witnesses**:
  - `Papers.arxiv_2411_11663.ex32_gl3_gl2_rowLen_not_fitsInBox` (`Papers/arxiv_2411_11663/Example32.lean`)
    proves that the partition `(3, 0)` does not fit in the `3 × 2` box (`¬ (twoRowDiagram 3 0 ...).FitsInBox 3 2`).
  - `Papers.arxiv_2411_11663.ex32_gl3_gl2_no_eval_neg64` (`Papers/arxiv_2411_11663/Example32.lean`)
    proves that for every `\lambda \in BoxDiagram 3 2` and every `\sigma \in shuffles 3 2`, the
    Schur evaluation `s_\lambda(\sigma \rho)` never equals `-64`.
  - `Papers.arxiv_2411_11663.ex32_bullet_10_30` (`Papers/arxiv_2411_11663/Example32.lean`) proves
    `ex32Bullet (ex32Basis 1) (ex32Basis 4) = ex32Basis 6 - (4 : ℚ) • ex32Basis 0 + (5 : ℚ) • ex32Basis 2`.
- **Formalized repair**: Example 3.2 is formalized for `k = 2, m = 3` (`\mathfrak{gl}_2 \oplus \mathfrak{gl}_3`)
  in `Papers/arxiv_2411_11663/Example32.lean`, verifying the exact `10 × 10` inverse pair
  `ex32M`/`ex32MInv`, all `45` bullet products (`ex32_bullet_10_10`–`ex32_bullet_33_33`), and
  Littlewood–Richardson recovery across all `10 × 10 × 10` triples.
