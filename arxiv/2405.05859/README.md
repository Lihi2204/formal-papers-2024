# Abelian Subalgebras and Ideals of Maximal Dimension in Poisson Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Abelian Subalgebras and Ideals of Maximal Dimension in Poisson algebras*
(`arXiv:2405.05859v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Abelian Subalgebras and Ideals of Maximal Dimension in Poisson algebras*
- **Author(s)**: Amir Fernández Ouaridi, Rosa María Navarro, David A. Towers
- **Copyright**: Copyright © 2024 Amir Fernández Ouaridi, Rosa María Navarro, David A. Towers
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.05859 (`arXiv:2405.05859v1`); DOI:
  https://doi.org/10.1016/j.jalgebra.2024.07.032; *Journal of Algebra* (2024).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, propositions, lemmas, theorems, corollaries,
remarks, and invariant tables of `main.tex` (`arXiv:2405.05859v1`),
including:

- **Section 2 (Basic concepts and preliminaries)**: dialgebras, non-unital commutative Poisson
  algebras, derived and lower central series, solvability, nilpotency, normalizers, the
  self-normalizer obstruction for proper subalgebras of nilpotent dialgebras (Proposition 2.1),
  Proposition 2.2, Remark 2.1, and the Lie-part functor.
- **Section 3 (Maximal subalgebras of Poisson algebras)**: ideal promotion for maximal-dimension
  abelian Lie ideals (Proposition 3.1), existence of 1-dimensional subalgebras (Lemma 3.1),
  codimension-one maximal ideals (Proposition 3.2), codimension-one maximal abelian subalgebras
  over algebraically closed fields via Fitting decompositions (Theorem 3.1), 2-step solvability
  (Corollary 3.1), the `L₁(γ) ⊕ F^{n-3}` classification (Lemma 3.2), and the complex
  codimension-two dichotomy (Proposition 3.3).
- **Section 4 (Invariants `α` and `β` for Poisson algebras)**:
  - Definition and invariance of `α`, `β`, `α_A`, `β_A`, `α_L`, `β_L` and their elementary
    inequalities (including Remark 4.1).
  - Section 4.1: associative-commutative equality `α_A = β_A` (Proposition 4.1), codimension-one
    Poisson equality `α = n - 1 → β = n - 1` (Lemma 4.1), and ideal promotion for non-trivial
    Poisson algebras (Theorem 4.1).
  - Section 4.2: the full codimension-two theory over arbitrary fields (Lemma 4.2, Theorem 4.2,
    Lemma 4.3, Remark 4.3, Lemma 4.4, Remark 4.4, Theorem 4.3, Theorem 4.4, and Corollary 4.1),
    over algebraically closed fields (Theorem 4.5 and Corollary 4.2), and for nilpotent Poisson
    and Lie algebras (Theorem 4.6).
- **Section 5 (Distinguished Poisson algebras)**:
  - Section 5.1: real and complex oscillator Poisson algebras `𝔓_{λ, μ}^n` (Remark 5.1 and
    Theorem 5.1).
  - Section 5.2: null-filiform and filiform associative commutative Poisson algebras
    `𝒫_0^n` and `𝒫_{1,1}^n, …, 𝒫_{1,5}^n`.
  - Section 5.3: classification of complex Poisson structures on the model filiform Lie algebra
    `L^n` (Theorem 5.2) and all six invariants across all parameter regimes (Remark 5.3).
  - Section 5.4 & 5.5: all six invariants for every compiled entry of Table 1 (3-dimensional
    complex Poisson algebras `𝒫_{3,14}`–`𝒫_{3,20}`) and Table 2 (4-dimensional nilpotent complex
    Poisson algebras `𝒫_{4,7}`–`𝒫_{4,26}`), together with the structural remarks on `𝒫_{3,14}`,
    `𝒫_{3,18}`, `𝒫_{3,20}`, and `𝒫_{4,12}`.

## Formalization Notes

Three minor statement discrepancies in `arXiv:2405.05859v1` (`main.tex`)
are formally refuted by explicit counterexamples under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and paired with sharp repaired theorems covering all downstream
results:

1. **Characteristic-two outer-derivation branch in Section 4.2**:
   - *Compiled locations*: Theorem 4.2, Case (2) (`main.tex:426-435`, proof at `main.tex:472-473`),
     Theorem 4.4, Case (3) (`main.tex:599-609`, general codimension-two classification theorem for
     Poisson algebras), Corollary 4.1, Case (3) (`main.tex:615-622`, codimension-two classification
     corollary for Lie algebras), and Theorem 4.5 (`main.tex:624-628`, over an algebraically closed
     field).
   - *Observation*: In the proof of Case (2) of Theorem 4.2 (`main.tex:472-473`), the
     relation `[e_1, [y, e_j]] = -\lambda [y, e_j]` (`j > 2`) is used to conclude `[y, e_j] = 0`
     because the eigenvalues of `Q_{e_1}|_A` are `0` and `+\lambda \neq 0`. When
     `\mathrm{char}(\mathbb{F}) = 2`, however, `-\lambda = +\lambda`, so `[y, e_j]` can be a
     nonzero multiple of `[e_1, e_2]` for some `j > 2`. This yields the 4-dimensional
     characteristic-two outer-derivation Lie algebra
     `\mathfrak{q}_4(I_2 + \gamma E_{21}, E_{21}) \oplus \mathbb{F}^{n-4}` (with trivial
     associative multiplication), which has `\alpha = n - 2`, `\beta = n - 4`, a codimension-two
     abelian subalgebra inside a non-ideal codimension-one subalgebra, and non-solvable Lie algebra
     not Lie-isomorphic to `L_1(\gamma) \oplus \mathbb{F}^{n-3}` or
     `\mathfrak{q}_3(\lambda) \oplus \mathbb{F}^{n-3}`. Moreover, the commuting matrix `E_{21}`
     has reducible characteristic polynomial `t^2`, over `\mathbb{Z}/2\mathbb{Z}` no traceless
     `2 \times 2` matrix has irreducible characteristic polynomial, and over
     `\overline{\mathbb{F}_2}` the base field is algebraically closed.
   - *Counterexamples*: `Papers.arxiv_2405_05859.PoissonAlgebra.counterexample_lPACODIM2a_charTwo`,
     `Papers.arxiv_2405_05859.PoissonAlgebra.counterexample_lPACODIM2a_and_general_zmod2`,
     `Papers.arxiv_2405_05859.LieAlgebra.counterexample_codimTwo_cor_zmod2`, and
     `Papers.arxiv_2405_05859.PoissonAlgebra.counterexample_PACODIM2_algClosed_charTwo`
     ([`CharTwoCounterexamples.lean`](Papers/arxiv_2405_05859/CharTwoCounterexamples.lean)).
   - *Sharp repairs*: When `(2 : F) ≠ 0`, the original statements hold verbatim
     (`codimTwo_of_codimOne_not_isLieIdeal_of_two_ne_zero`,
     `codimTwo_of_exists_codimOne_isSubalgebra_of_two_ne_zero`,
     `codimTwo_algClosed_of_two_ne_zero` in
     [`CodimTwoSubalgebraCase2.lean`](Papers/arxiv_2405_05859/CodimTwoSubalgebraCase2.lean);
     `PoissonAlgebra.codimTwo_classification_of_two_ne_zero` and
     `LieAlgebra.codimTwo_classification_of_two_ne_zero` in
     [`CodimTwoClassification.lean`](Papers/arxiv_2405_05859/CodimTwoClassification.lean)). Over arbitrary fields of any
     characteristic, the sharp classifications include the characteristic-two outer-derivation
     branch `\mathfrak{q}_4(I_2 + \gamma E_{21}, E_{21}) \oplus \mathbb{F}^{n-4}`
     (`beta = n - 4`) (`codimTwo_of_codimOne_not_isLieIdeal`,
     `codimTwo_of_exists_codimOne_isSubalgebra`, `codimTwo_algClosed`,
     `PoissonAlgebra.codimTwo_classification`, `LieAlgebra.codimTwo_classification`), while
     Corollary 4.2 (`main.tex:639-641`) holds unconditionally in every characteristic
     (`beta_add_two_eq_of_alpha_add_two_eq_of_lieIsSolvable`).

2. **Inequality direction for the real oscillator algebra in Section 4**:
   - *Compiled location*: Remark 4.1 (`main.tex:356-358`, following the
     definition of `\alpha` and `\beta` in Section 4).
   - *Observation*: The final sentence prints
     `\alpha(\mathfrak{P}_{1, \mu}^1) < \beta(\mathfrak{P}_{1, \mu}^1)`. Since every abelian
     ideal is an abelian subalgebra, `\beta(\mathcal{P}) \leq \alpha(\mathcal{P})` holds for
     every finite-dimensional Poisson algebra (`PoissonAlgebra.beta_le_alpha` in
     [`Defs.lean`](Papers/arxiv_2405_05859/Defs.lean)), matching Remark 5.1 (`main.tex:700-703`), which
     gives `\alpha(\mathfrak{P}_{\lambda, \mu}^n) = n + 1` and
     `\beta(\mathfrak{P}_{\lambda, \mu}^n) = 1`.
   - *Counterexample and repair*: `Papers.arxiv_2405_05859.PoissonAlgebra.beta_le_alpha`
     ([`Defs.lean`](Papers/arxiv_2405_05859/Defs.lean)), together with
     `Papers.arxiv_2405_05859.PoissonAlgebra.oscillator_real_alpha`,
     `Papers.arxiv_2405_05859.PoissonAlgebra.oscillator_real_beta`, and
     `Papers.arxiv_2405_05859.PoissonAlgebra.oscillator_real_beta_lt_alpha`
     ([`Oscillator.lean`](Papers/arxiv_2405_05859/Oscillator.lean)), establishing `\beta < \alpha` for all `n \geq 1`,
     `\lambda_i > 0`, and `\mu \in \mathbb{R}`.

3. **Model filiform invariant remark in Section 5.3**:
   - *Compiled location*: Remark 5.3 (`main.tex:805-816`, following
     Theorem 5.2, items (1), (2), and (4)).
   - *Observations*:
     - Item (1) (`\lambda_1 \lambda_3 \neq 0`, `main.tex:808`) claims
       `\alpha_A(\mathcal{P}) = \beta_A(\mathcal{P}) = n - 2` and
       `\alpha(\mathcal{P}) = \beta(\mathcal{P}) = n - 2` for `n \geq 3`. Over `\mathbb{C}`,
       `\lambda_1 t^2 + 2 \lambda_2 t + \lambda_3 = 0` has a root `t \in \mathbb{C}`, so
       `v = t x_0 + x_1` satisfies `v^2 = 0` and `\mathrm{span}(v, x_2, \dots, x_{n-1})` is an
       associative abelian ideal of dimension `n - 1`, giving `\alpha_A = \beta_A = n - 1` for all
       `n \geq 3`; at `n = 3`, `x_2` is Lie-central so `\alpha = \beta = 2`, while
       `\alpha = \beta = n - 2` holds for all `n \geq 4`.
     - Item (2) (`\lambda_1 = \lambda_3 = 0`, `main.tex:810`) claims `\alpha_A = \beta_A = n - 1`
       also when `\mathcal{P}_A` is trivial (`\lambda_2 = 0`), whereas for trivial associative
       multiplication `\alpha_A = \beta_A = n`.
     - Item (4) (`\lambda_3 \neq 0, \lambda_1 = 0`, `main.tex:813`) claims `\alpha = \beta = n - 2`
       for all `n \geq 3`, whereas at `n = 3` (`[x_0, x_2]` absent) `x_2` is Lie-central and
       `\alpha = \beta = 2`, while `\alpha = \beta = n - 2` holds for all `n \geq 4`.
   - *Counterexamples and repairs* ([`ModelFiliformInvariants.lean`](Papers/arxiv_2405_05859/ModelFiliformInvariants.lean)):
     `Papers.arxiv_2405_05859.PoissonAlgebra.modelFiliform_case1_counterexample_alphaA`,
     `Papers.arxiv_2405_05859.PoissonAlgebra.modelFiliform_case1_three_counterexample_alpha`,
     `Papers.arxiv_2405_05859.PoissonAlgebra.modelFiliform_case2_trivial_counterexample_alphaA`,
     and `Papers.arxiv_2405_05859.PoissonAlgebra.modelFiliform_case4_three_counterexample_alpha`,
     alongside the complete regime theorems `modelFiliform_case1_alphaA_eq_betaA`,
     `modelFiliform_case1_three`, `modelFiliform_case1_four_le`, `modelFiliform_case2`,
     `modelFiliform_case3`, `modelFiliform_case4_alphaA_eq_betaA`, `modelFiliform_case4_three`, and
     `modelFiliform_case4_four_le`.

## Module Map

- [`Papers/arxiv_2405_05859.lean`](Papers/arxiv_2405_05859/): top-level umbrella module exporting
  all modules below.
- [`Basic.lean`](Papers/arxiv_2405_05859/Basic.lean): Section 2 dialgebras, non-unital Poisson algebras, normalizers,
  Proposition 2.1, Proposition 2.2, Remark 2.1, and `PoissonAlgebra.LiePart`.
- [`Defs.lean`](Papers/arxiv_2405_05859/Defs.lean): Poisson quotients, `PoissonEquiv`, and the invariants `alpha`, `beta`,
  `alphaA`, `betaA`, `alphaL`, `betaL`.
- [`MaximalSubalgebras.lean`](Papers/arxiv_2405_05859/MaximalSubalgebras.lean): Section 3 (Proposition 3.1, Lemma 3.1,
  Proposition 3.2, Theorem 3.1, Fitting decomposition) and Section 4.1 (Proposition 4.1).
- [`CodimOne.lean`](Papers/arxiv_2405_05859/CodimOne.lean): Section 3 (Corollary 3.1, Remark 3.2) and Section 4.1
  (Lemma 4.1, Theorem 4.1, `ZeroMul` Lie algebra bridge).
- [`Models.lean`](Papers/arxiv_2405_05859/Models.lean): `AbelianLie`, `L1`, `L1Prod`, `P4`, and `Pn`.
- [`ModelsQ3.lean`](Papers/arxiv_2405_05859/ModelsQ3.lean): `Q3`, `Q3Lie`, `Q3Prod`, `Q4Prod`, Remark 4.3, Lemma 4.4, and
  Remark 4.4.
- [`ModelsQ4.lean`](Papers/arxiv_2405_05859/ModelsQ4.lean): `Q4`, `Q4Lie`, characteristic-two finite-field criterion, and
  the `(ℤ/2ℤ)(s)` semisimple example (Remark 4.5).
- [`ModelsQProd.lean`](Papers/arxiv_2405_05859/ModelsQProd.lean): `2 × 2` commuting endomorphism bounds and center / `beta`
  formulas for `Q3Prod` and `Q4Prod`.
- [`Sl2Plus.lean`](Papers/arxiv_2405_05859/Sl2Plus.lean): `Pn` annihilator/center invariants and Lemma 3.2.
- [`CodimTwoSubalgebra.lean`](Papers/arxiv_2405_05859/CodimTwoSubalgebra.lean): Lemma 4.2, Lemma 4.3, Theorem 4.2 Case (1),
  and Theorem 4.6 (nilpotent codimension-two theorem).
- [`CharTwoCounterexamples.lean`](Papers/arxiv_2405_05859/CharTwoCounterexamples.lean): the characteristic-two family
  `𝔮₄(I₂ + γ E₂₁, E₂₁)` and counterexamples over characteristic-two fields, `ZMod 2`, and
  `AlgebraicClosure (ZMod 2)`.
- [`CodimTwoSubalgebraCase2.lean`](Papers/arxiv_2405_05859/CodimTwoSubalgebraCase2.lean): Theorem 4.2 Case (2) and
  combined statement, Theorem 4.5, Corollary 4.2, and Proposition 3.3.
- [`CodimTwoMaximal.lean`](Papers/arxiv_2405_05859/CodimTwoMaximal.lean): Theorem 4.3 (maximal codimension-two abelian
  subalgebras over arbitrary fields).
- [`CodimTwoClassification.lean`](Papers/arxiv_2405_05859/CodimTwoClassification.lean): Theorem 4.4 (general
  codimension-two classification for Poisson algebras) and Corollary 4.1 (Lie algebra corollary).
- [`Oscillator.lean`](Papers/arxiv_2405_05859/Oscillator.lean): Section 5.1 real and complex oscillator Poisson algebras
  (Remark 5.1 and Theorem 5.1) and Remark 4.1.
- [`AssocFiliform.lean`](Papers/arxiv_2405_05859/AssocFiliform.lean): Section 5.2 null-filiform and filiform associative
  commutative Poisson algebras.
- [`ModelFiliform.lean`](Papers/arxiv_2405_05859/ModelFiliform.lean) and
  [`ModelFiliformInvariants.lean`](Papers/arxiv_2405_05859/ModelFiliformInvariants.lean): Section 5.3 model filiform
  classification (Theorem 5.2), invariants across all regimes (Remark 5.3), and counterexamples.
- [`LowDimTables.lean`](Papers/arxiv_2405_05859/LowDimTables.lean), [`LowDimTables4A.lean`](Papers/arxiv_2405_05859/LowDimTables4A.lean), and
  [`LowDimTables4B.lean`](Papers/arxiv_2405_05859/LowDimTables4B.lean): Section 5.4 Table 1 (`𝒫_{3,14}`–`𝒫_{3,20}`) and
  Section 5.5 Table 2 (`𝒫_{4,7}`–`𝒫_{4,26}`) with all accompanying structural remarks.
- [`Nonvacuity.lean`](Papers/arxiv_2405_05859/Nonvacuity.lean): unconditional non-degenerate joint-hypothesis witness
  theorems for Sections 2–5.
